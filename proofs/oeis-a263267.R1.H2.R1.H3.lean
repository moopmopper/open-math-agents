import OMAReductions.R_oeis_a263267_R1_H2_R1
import Mathlib

/-!
Strong induction on `m`: above the window, `A049820 m` is smaller than `m` and still at
least `r^2` by the bound, so it reaches `z`, and `m` takes one more step.
-/

open OMA.S_oeis_a263267

namespace OMA.P_oeis_a263267_R1_H2_R1_H3

theorem test_H3 : ∀ (_bound : ∀ r m : ℕ, (r + 1) ^ 2 ≤ m → r ^ 2 ≤ A049820 m) (r z : ℕ),
    (∀ x : ℕ, r ^ 2 ≤ x → x < (r + 1) ^ 2 → ∃ j ≤ x, A049820^[j] x = z) →
    ∀ m : ℕ, r ^ 2 ≤ m → ∃ j ≤ m, A049820^[j] m = z := by
  intro bound r z hwin m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hlt : m < (r + 1) ^ 2
    · exact hwin m hm hlt
    · push Not at hlt
      have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hlt
      have hcard : 0 < (Nat.divisors m).card :=
        Finset.card_pos.mpr ⟨m, Nat.mem_divisors_self m hm0.ne'⟩
      have hdec : A049820 m < m := by
        unfold A049820
        omega
      obtain ⟨j, hj, hjz⟩ := ih (A049820 m) hdec (bound r m hlt)
      refine ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hjz

end OMA.P_oeis_a263267_R1_H2_R1_H3

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H3 :=
  OMA.P_oeis_a263267_R1_H2_R1_H3.test_H3
