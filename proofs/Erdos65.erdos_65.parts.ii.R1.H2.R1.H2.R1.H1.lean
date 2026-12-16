import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1
import Mathlib
-- Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R1.H1
-- Credit: @moopmopper

/-!
Disproof. As stated, `H1` has no lower bound on `k`, and it fails for `k ≤ 1`. Take `k = 0` and the
complete graph on two vertices (a single edge): the hypothesis reads `0 * (2 - 1) < 2 * 1`, which
holds, but the graph has no cycle at all, since a cycle has length at least `3` and visits that many
distinct vertices. (A tree on `n ≥ 2` vertices with `k = 1` is another counterexample.)

The Erdős–Gallai cycle theorem needs `k ≥ 2`. The reduction only applies `H1` with `k = a ≥ 2`, so
adding the hypothesis `2 ≤ k` to `H1` repairs this branch.
-/

open SimpleGraph

theorem OMA.disproof : ¬ OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro h
  have hpos : 0 * (Fintype.card (Fin 2) - 1) < 2 * (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard := by
    have hne : ((⊤ : SimpleGraph (Fin 2)).edgeSet).Nonempty :=
      ⟨s((0 : Fin 2), 1), by simp⟩
    have := (Set.ncard_pos (Set.toFinite _)).mpr hne
    omega
  obtain ⟨m, ⟨a, w, hw, hlen⟩, -⟩ := h (Fin 2) ⊤ 0 hpos
  have h3 := hw.three_le_length
  have hcard := hw.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support, Fintype.card_fin] at hcard
  omega
