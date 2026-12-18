import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
Any two 5-subsets of `Fin 17` are equinumerous, so a bijection between them extends to a
permutation of `Fin 17` (`Equiv.extendSubtype`).
-/

namespace OMA.P_Erdos835_johnson_R1_H2

theorem test_H2 : ∀ B : Finset (Fin 17), B.card = 5 →
    ∃ e : Equiv.Perm (Fin 17), B.map e.toEmbedding = ({0, 1, 2, 3, 4} : Finset (Fin 17)) := by
  intro B hB
  classical
  have hT : ({0, 1, 2, 3, 4} : Finset (Fin 17)).card = 5 := by decide
  have hc : Fintype.card {x // x ∈ B} =
      Fintype.card {x // x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 17))} := by
    simp only [Fintype.card_coe, hB, hT]
  let e0 := Fintype.equivOfCardEq hc
  refine ⟨e0.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    simp only [Equiv.toEmbedding_apply]
    rw [Equiv.extendSubtype_apply_of_mem e0 x hx]
    exact (e0 ⟨x, hx⟩).2
  · rw [Finset.card_map, hB, hT]

end OMA.P_Erdos835_johnson_R1_H2

theorem OMA.solution :
    OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Erdos835_johnson_R1_H2.test_H2
