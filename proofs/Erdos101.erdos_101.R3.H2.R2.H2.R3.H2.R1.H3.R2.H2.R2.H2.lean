import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R2
import Mathlib

/-!
Every `L ∈ A` is the line through two distinct points of `S` and contains exactly four points of
`S`. (1) Double counting incidences: `∑_{p ∈ S} #{L ∈ A | p ∈ L} = ∑_{L ∈ A} #(S ∩ L) = 4 |A|`.
(2) Fix `p ∈ S`. For each line `L ∈ A` through `p`, the set `(S ∩ L) \ {p}` has three points, and
these sets are pairwise disjoint: two distinct points of a line span that line, so two lines through
`p` sharing another point coincide. Their union lies in `S \ {p}`, so
`3 · #{L ∈ A | p ∈ L} ≤ |S| - 1`.
-/

open Finset AffineSubspace EuclideanGeometry
open scoped Classical

/-- Two distinct points of the line through `a ≠ b` span that same line. -/
theorem e101_line_eq {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²)) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
  have hle : affineSpan ℝ ({p, q} : Set ℝ²) ≤ affineSpan ℝ ({a, b} : Set ℝ²) :=
    affineSpan_pair_le_of_mem_of_mem hp hq
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ _ hle
  · have hle' := AffineSubspace.direction_le hle
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair] at hle' ⊢
    apply Submodule.eq_of_le_of_finrank_eq hle'
    rw [finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  · exact ⟨p, subset_affineSpan ℝ _ (Set.mem_insert p _)⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R2.H2 := by
  intro S A hA
  have hfacts : ∀ L ∈ A, (∃ a b : ℝ², a ≠ b ∧ L = affineSpan ℝ ({a, b} : Set ℝ²)) ∧
      (S.filter (fun x => x ∈ L)).card = 4 := by
    intro L hL
    have h := hA L hL
    simp only [linesWithPointsFor, Set.mem_ofPred_eq] at h
    obtain ⟨⟨a, ha, b, hb, hab, hL'⟩, hc⟩ := h
    refine ⟨⟨a, b, hab, hL'.symm⟩, ?_⟩
    have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
        ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
      ext x
      simp [and_comm]
    rw [hset, Set.ncard_coe_finset] at hc
    exact hc
  constructor
  · calc ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card
        = ∑ L ∈ A, (S.filter (fun x => x ∈ L)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ L ∈ A, 4 := Finset.sum_congr rfl (fun L hL => (hfacts L hL).2)
      _ = 4 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    let O : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
    have hO : ∀ L ∈ A.filter (fun L => p ∈ L), (O L).card = 3 := by
      intro L hL
      rw [Finset.mem_filter] at hL
      have h4 := (hfacts L hL.1).2
      show ((S.filter (fun x => x ∈ L)).erase p).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL.2⟩), h4]
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset _) :
        Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint O := by
      intro L1 h1 L2 h2 hne
      show Disjoint (O L1) (O L2)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [O, Finset.mem_erase, Finset.mem_filter] at hx1 hx2
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      obtain ⟨⟨a1, b1, hab1, rfl⟩, -⟩ := hfacts L1 h1.1
      obtain ⟨⟨a2, b2, hab2, rfl⟩, -⟩ := hfacts L2 h2.1
      apply hne
      rw [← e101_line_eq hab1 (Ne.symm hx1.1) h1.2 hx1.2.2,
        ← e101_line_eq hab2 (Ne.symm hx2.1) h2.2 hx2.2.2]
    have hsub : (A.filter (fun L => p ∈ L)).biUnion O ⊆ S.erase p := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨L, -, hx⟩ := hx
      simp only [O, Finset.mem_erase, Finset.mem_filter] at hx
      exact Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hO, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hp] at hcard
    omega
