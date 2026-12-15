import OMAReductions.R_wp_ryser_s_conjecture_R2_H2_R1
import Mathlib

/-!
Rank two is König's theorem for bipartite graphs, derived here from Hall's theorem
(`Finset.all_card_le_biUnion_card_iff_exists_injective`) by the deficiency argument.

Each edge is the pair of its part-`0` vertex and its part-`1` vertex. For a set `s` of part-`0`
vertices let `N(s)` be its set of part-`1` neighbours, and choose `s0` maximising
`|s| - |N(s)|`; call this maximum `δ ≥ 0`. Adding `δ` new right vertices joined to every
part-`0` vertex makes Hall's condition hold, so there is an injection `f` sending each part-`0`
vertex to a neighbour or to a new vertex. At most `δ` vertices go to new vertices; the others
give a matching `M` of size at least `#(part 0) - δ`. The set
`T = (part 0 \ s0) ∪ N(s0)` meets every edge and has size `#(part 0) - |s0| + |N(s0)|`, which is
`#(part 0) - δ ≤ |M|`.
-/

namespace OMA.RyserRankTwoAux

/-- The part-`1` vertices that share an edge with `l`. -/
def nbr {V : Type} [Fintype V] [DecidableEq V] (part : V → Fin 2) (H : Finset (Finset V))
    (l : V) : Finset V :=
  Finset.univ.filter (fun r => part r = 1 ∧ ∃ e ∈ H, l ∈ e ∧ r ∈ e)

theorem mem_nbr {V : Type} [Fintype V] [DecidableEq V] (part : V → Fin 2)
    (H : Finset (Finset V)) (l r : V) :
    r ∈ nbr part H l ↔ part r = 1 ∧ ∃ e ∈ H, l ∈ e ∧ r ∈ e := by
  unfold nbr
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

end OMA.RyserRankTwoAux

open OMA.RyserRankTwoAux in
theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R2_H2_R1.H1 := by
  intro V _ _ part H _ hpart
  -- Every edge is the pair formed by its part-0 vertex and its part-1 vertex.
  have hpair : ∀ e ∈ H, ∀ a ∈ e, ∀ b ∈ e, part a = 0 → part b = 1 → e = {a, b} := by
    intro e he a ha b hb ha0 hb1
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      have h01 : part v = 0 ∨ part v = 1 := by
        generalize part v = x
        fin_cases x <;> simp
      rcases h01 with h0 | h1
      · exact Or.inl ((hpart e he 0).unique ⟨hv, h0⟩ ⟨ha, ha0⟩)
      · exact Or.inr ((hpart e he 1).unique ⟨hv, h1⟩ ⟨hb, hb1⟩)
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
  -- A set of part-0 vertices of maximal deficiency `|s| - |N(s)|`.
  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Finset {v : V // part v = 0}))
    (fun s => (s.card : ℤ) - ((s.biUnion (fun l => nbr part H l.1)).card : ℤ))
    Finset.univ_nonempty
  have hNB0 : (s0.biUnion (fun l => nbr part H l.1)).card ≤ s0.card := by
    have h := hs0 ∅ (Finset.mem_univ _)
    simp only [Finset.card_empty, Finset.biUnion_empty, Nat.cast_zero, sub_zero] at h
    omega
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ, δ = s0.card - (s0.biUnion (fun l => nbr part H l.1)).card :=
    ⟨_, rfl⟩
  have hδ : ∀ s : Finset {v : V // part v = 0},
      s.card ≤ (s.biUnion (fun l => nbr part H l.1)).card + δ := by
    intro s
    have h : (s.card : ℤ) - ((s.biUnion (fun l => nbr part H l.1)).card : ℤ) ≤
        (s0.card : ℤ) - ((s0.biUnion (fun l => nbr part H l.1)).card : ℤ) :=
      hs0 s (Finset.mem_univ _)
    omega
  -- Hall's theorem after adding `δ` extra part-1 vertices joined to every part-0 vertex.
  have hall : ∀ s : Finset {v : V // part v = 0}, s.card ≤
      (s.biUnion (fun l => (nbr part H l.1).disjSum (Finset.univ : Finset (Fin δ)))).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨l0, hl0⟩
    · simp
    · calc s.card ≤ (s.biUnion (fun l => nbr part H l.1)).card + δ := hδ s
        _ = ((s.biUnion (fun l => nbr part H l.1)).disjSum
              (Finset.univ : Finset (Fin δ))).card := by
          rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_biUnion]
          rcases x with r | d
          · rw [Finset.inl_mem_disjSum, Finset.mem_biUnion] at hx
            obtain ⟨l, hl, hr⟩ := hx
            exact ⟨l, hl, Finset.inl_mem_disjSum.mpr hr⟩
          · exact ⟨l0, hl0, Finset.inr_mem_disjSum.mpr (Finset.mem_univ d)⟩
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  -- The real partner of a part-0 vertex matched into `V`.
  obtain ⟨g, hfg⟩ : ∃ g : {v : V // part v = 0} → V,
      ∀ l, (f l).isLeft = true → f l = Sum.inl (g l) := by
    refine ⟨fun l => Sum.elim id (fun _ => l.1) (f l), fun l hl => ?_⟩
    show f l = Sum.inl (Sum.elim id (fun _ => l.1) (f l))
    cases h : f l with
    | inl r => rfl
    | inr d => simp [h] at hl
  have hedge : ∀ l, (f l).isLeft = true → ({l.1, g l} : Finset V) ∈ H ∧ part (g l) = 1 := by
    intro l hl
    have h1 := hft l
    rw [hfg l hl] at h1
    have hr : g l ∈ nbr part H l.1 := Finset.inl_mem_disjSum.mp h1
    obtain ⟨hpg, e, he, hle, hge⟩ := (mem_nbr part H l.1 (g l)).mp hr
    rw [← hpair e he l.1 hle (g l) hge l.2 hpg]
    exact ⟨he, hpg⟩
  -- The matched part-0 vertices and the matching they give.
  obtain ⟨A, hA⟩ : ∃ A : Finset {v : V // part v = 0},
      A = Finset.univ.filter (fun l => (f l).isLeft = true) := ⟨_, rfl⟩
  have hAmem : ∀ l, l ∈ A → (f l).isLeft = true := by
    intro l hl
    rw [hA, Finset.mem_filter] at hl
    exact hl.2
  obtain ⟨M, hM⟩ : ∃ M : Finset (Finset V), M = A.image (fun l => ({l.1, g l} : Finset V)) :=
    ⟨_, rfl⟩
  have hMH : M ⊆ H := by
    intro e he
    rw [hM, Finset.mem_image] at he
    obtain ⟨l, hl, rfl⟩ := he
    exact (hedge l (hAmem l hl)).1
  have hdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint e e' := by
    intro e he e' he' hne
    rw [hM, Finset.mem_image] at he he'
    obtain ⟨l, hl, rfl⟩ := he
    obtain ⟨l', hl', rfl⟩ := he'
    have hll : l ≠ l' := by
      rintro rfl
      exact hne rfl
    have hg1 := (hedge l (hAmem l hl)).2
    have hg1' := (hedge l' (hAmem l' hl')).2
    have hgg : g l ≠ g l' := by
      intro h
      apply hll
      apply hfinj
      rw [hfg l (hAmem l hl), hfg l' (hAmem l' hl'), h]
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl
    · rcases hv' with h | h
      · exact hll (Subtype.ext h)
      · have h0 := l.2
        rw [h, hg1'] at h0
        exact absurd h0 (by decide)
    · rcases hv' with h | h
      · have h0 := l'.2
        rw [← h, hg1] at h0
        exact absurd h0 (by decide)
      · exact hgg h
  have hMcard : M.card = A.card := by
    rw [hM]
    apply Finset.card_image_of_injOn
    intro l hl l' hl' heq
    have heq' : ({l.1, g l} : Finset V) = {l'.1, g l'} := heq
    have hmem : l.1 ∈ ({l'.1, g l'} : Finset V) := by
      rw [← heq']
      exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Subtype.ext h
    · have h0 := l.2
      rw [h, (hedge l' (hAmem l' hl')).2] at h0
      exact absurd h0 (by decide)
  -- At most `δ` part-0 vertices are sent to the extra vertices.
  have hB : (Finset.univ.filter (fun l : {v : V // part v = 0} => ¬ (f l).isLeft = true)).card
      ≤ δ := by
    calc (Finset.univ.filter (fun l : {v : V // part v = 0} => ¬ (f l).isLeft = true)).card
        = ((Finset.univ.filter
            (fun l : {v : V // part v = 0} => ¬ (f l).isLeft = true)).image f).card :=
          (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ ((Finset.univ : Finset (Fin δ)).map Function.Embedding.inr).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
          have hl' := (Finset.mem_filter.mp hl).2
          cases h : f l with
          | inl r =>
            rw [h] at hl'
            simp at hl'
          | inr d => simp
      _ = δ := by simp
  have hAB := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {v : V // part v = 0})) (fun l => (f l).isLeft = true)
  rw [Finset.card_univ, ← hA] at hAB
  have hs0le := Finset.card_le_univ s0
  -- The cover: part-0 vertices outside `s0` together with the neighbours of `s0`.
  refine ⟨(s0ᶜ).map (Function.Embedding.subtype _) ∪ s0.biUnion (fun l => nbr part H l.1),
    ?_, M, hMH, hdisj, ?_⟩
  · intro e he
    obtain ⟨a, ⟨hae, ha0⟩, -⟩ := hpart e he 0
    obtain ⟨b, ⟨hbe, hb1⟩, -⟩ := hpart e he 1
    by_cases hs : (⟨a, ha0⟩ : {v : V // part v = 0}) ∈ s0
    · refine ⟨b, Finset.mem_inter.mpr ⟨hbe, Finset.mem_union_right _ ?_⟩⟩
      rw [Finset.mem_biUnion]
      exact ⟨⟨a, ha0⟩, hs, (mem_nbr part H a b).mpr ⟨hb1, e, he, hae, hbe⟩⟩
    · refine ⟨a, Finset.mem_inter.mpr ⟨hae, Finset.mem_union_left _ ?_⟩⟩
      rw [Finset.mem_map]
      exact ⟨⟨a, ha0⟩, Finset.mem_compl.mpr hs, rfl⟩
  · calc ((s0ᶜ).map (Function.Embedding.subtype _) ∪
          s0.biUnion (fun l => nbr part H l.1)).card
        ≤ ((s0ᶜ).map (Function.Embedding.subtype _)).card +
            (s0.biUnion (fun l => nbr part H l.1)).card := Finset.card_union_le _ _
      _ = (Fintype.card {v : V // part v = 0} - s0.card) +
            (s0.biUnion (fun l => nbr part H l.1)).card := by
          rw [Finset.card_map, Finset.card_compl]
      _ ≤ A.card := by omega
      _ = M.card := hMcard.symm
