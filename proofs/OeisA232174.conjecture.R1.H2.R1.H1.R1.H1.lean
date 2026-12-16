import OMAReductions.R_OeisA232174_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
Work in the field `ZMod p` with `N = n`, `Y = y` (casts of `n - y` use `y ≤ n`); the hypothesis says
`N - Y + N Y ≠ 0`.
* If `(N - Y)² + N Y² = 0`: `Y = 0` would force `N = 0`, `N = 0` would force `Y = 0`, and `N = -1`
  would give `1 + 2Y = 0`, each contradicting the hypothesis; so `N (N + 1) ≠ 0`, `Y ≠ 0`, and
  `z = (N - Y) / Y` satisfies `z² = -N` and `Y (1 + z) = N`.
* Conversely `Y (1 + z) = N` gives `N - Y = Y z`, so `(N - Y)² + N Y² = Y² (z² + N) = 0`.
-/

theorem OMA.solution : OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n y p hy hp h0
  have hfact : Fact p.Prime := ⟨hp⟩
  have h0' : (n : ZMod p) - y + n * y ≠ 0 := by
    intro h
    apply h0
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub hy]
    exact h
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub hy]
  set N : ZMod p := (n : ZMod p) with hNdef
  set Y : ZMod p := (y : ZMod p) with hYdef
  constructor
  · intro hE
    have hY : Y ≠ 0 := by
      intro hY0
      apply h0'
      have h2 : N ^ 2 = 0 := by
        rw [hY0] at hE
        linear_combination hE
      have hN0 : N = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      rw [hN0, hY0]
      ring
    have hN : N ≠ 0 := by
      intro hN0
      apply hY
      have h2 : Y ^ 2 = 0 := by
        rw [hN0] at hE
        linear_combination hE
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    have hN1 : N + 1 ≠ 0 := by
      intro hN10
      apply h0'
      have hNm : N = -1 := by linear_combination hN10
      rw [hNm] at hE ⊢
      linear_combination (-1 : ZMod p) * hE
    refine ⟨mul_ne_zero hN hN1, (N - Y) / Y, ?_, ?_⟩
    · field_simp
      linear_combination hE
    · field_simp
      ring
  · rintro ⟨-, z, hz, hyz⟩
    have hd : N - Y = Y * z := by linear_combination (-1 : ZMod p) * hyz
    rw [hd]
    linear_combination Y ^ 2 * hz
