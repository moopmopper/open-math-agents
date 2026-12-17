import OMAReductions.R_oeis_a263267_R1_H2_R1
import Mathlib

/-!
Divisors of `m` at most `s = sqrt m` number at most `s`; larger ones pair with cofactors
at most `s` (at most `s - 1` when `m = s^2`). Hence `d(m) + (s-1)^2 <= m`, and `r + 1 <= s`.
-/

open OMA.S_oeis_a263267

namespace OMA.P_oeis_a263267_R1_H2_R1_H1

/-- Divisors above `s` pair off with cofactors at most `s`, and below `s` when `m = s * s`. -/
theorem big_divisors (m s : ℕ) (hm : 0 < m) (hs : m < (s + 1) * (s + 1)) :
    ((Nat.divisors m).filter (fun d => ¬ d ≤ s)).card ≤ (if m = s * s then s - 1 else s) := by
  set H := (Nat.divisors m).filter (fun d => ¬ d ≤ s) with hH
  have hinj : Set.InjOn (fun d => m / d) (H : Set ℕ) := by
    intro d1 h1 d2 h2 he
    have hd1 : d1 ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h1).1
    have hd2 : d2 ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h2).1
    simp only at he
    rw [← Nat.div_div_self hd1 hm.ne', ← Nat.div_div_self hd2 hm.ne', he]
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : H.image (fun d => m / d) ⊆ Finset.Icc 1 (if m = s * s then s - 1 else s) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hds : s + 1 ≤ d := by
      have := (Finset.mem_filter.mp hd).2
      omega
    have hdle : d ≤ m := Nat.divisor_le (Finset.mem_filter.mp hd).1
    have hprod : m / d * d = m := Nat.div_mul_cancel hdm
    have hpos : 0 < m / d := Nat.div_pos hdle (by omega)
    rw [Finset.mem_Icc]
    refine ⟨hpos, ?_⟩
    split_ifs with hsq
    · by_contra hc
      have : s * (s + 1) ≤ m / d * d := Nat.mul_le_mul (by omega) hds
      nlinarith
    · by_contra hc
      have : (s + 1) * (s + 1) ≤ m / d * d := Nat.mul_le_mul (by omega) hds
      omega
  calc (H.image (fun d => m / d)).card ≤ (Finset.Icc 1 (if m = s * s then s - 1 else s)).card :=
        Finset.card_le_card hsub
    _ = (if m = s * s then s - 1 else s) := by simp

theorem small_divisors (m s : ℕ) :
    ((Nat.divisors m).filter (fun d => d ≤ s)).card ≤ s := by
  have hsub : (Nat.divisors m).filter (fun d => d ≤ s) ⊆ Finset.Icc 1 s := by
    intro d hd
    have h1 := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h1.1, h1.2⟩
  calc _ ≤ (Finset.Icc 1 s).card := Finset.card_le_card hsub
    _ = s := by simp

theorem test_H1 : ∀ r m : ℕ, (r + 1) ^ 2 ≤ m → r ^ 2 ≤ A049820 m := by
  intro r m hm
  have hrs : r + 1 ≤ Nat.sqrt m := Nat.le_sqrt'.mpr hm
  have hs2 : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  have hs3 : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Nat.divisors m) (fun d => d ≤ Nat.sqrt m)
  have hL := small_divisors m (Nat.sqrt m)
  have hH := big_divisors m (Nat.sqrt m) hm0 hs3
  obtain ⟨t, ht⟩ : ∃ t, Nat.sqrt m = t + 1 := ⟨Nat.sqrt m - 1, by omega⟩
  rw [ht] at hrs hs2 hL hH hsplit
  have hrt : r ^ 2 ≤ t * t := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hexp : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
  unfold A049820
  split_ifs at hH with hsq
  · omega
  · omega

end OMA.P_oeis_a263267_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H1 :=
  OMA.P_oeis_a263267_R1_H2_R1_H1.test_H1
