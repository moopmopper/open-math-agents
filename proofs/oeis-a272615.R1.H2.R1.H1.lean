import OMAReductions.R_oeis_a272615_R1_H2_R1
import Mathlib

/-!
The step is false at `a = b = 1`: `2 ^ 1 - 2 ^ 1 = 0` has no base-4 digits, so it is vacuously
descending, while `1` is odd and `1 ≠ 1 - 1`. (The same happens at every odd `a = b`.)
-/

open OMA.S_oeis_a272615

theorem OMA.disproof : ¬ OMA.R_oeis_a272615_R1_H2_R1.H1 := by
  intro h
  have hdesc : DigitsDescending 4 (2 ^ 1 - 2 ^ 1) := by
    simp [DigitsDescending]
  have hr := (h 1 1 le_rfl).mp hdesc
  rcases hr with h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
