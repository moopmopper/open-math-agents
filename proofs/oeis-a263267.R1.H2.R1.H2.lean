import OMAReductions.R_oeis_a263267_R1_H2_R1
import Mathlib

/-!
Direct evaluation: 9, 10, 12 -> 6; 11 -> 9 -> 6; 14 -> 10 -> 6; 13, 15 -> 11 -> 9 -> 6.
-/

open OMA.S_oeis_a263267

namespace OMA.P_oeis_a263267_R1_H2_R1_H2

theorem test_H2 : ∀ x : ℕ, 3 ^ 2 ≤ x → x < 4 ^ 2 → ∃ j ≤ x, A049820^[j] x = 6 := by
  intro x h1 h2
  norm_num at h1 h2
  interval_cases x
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨3, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨3, by norm_num, by decide⟩

end OMA.P_oeis_a263267_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H2 :=
  OMA.P_oeis_a263267_R1_H2_R1_H2.test_H2
