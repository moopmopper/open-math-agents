import OMAReductions.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R3
import Mathlib

/-!
Second moment of the color classes. The four classes partition `ZMod p`, so their sizes sum to
`p`. For an odd prime `p = 4k+1` (resp. `4k+3`) each size is `k` or `k+1`, so exactly one
(resp. three) of the sizes equal `k+1`. In both cases
`4 * sum s(s-1) = 16k^2 - 8k = (p-1)(p-3)` (resp. `16k^2 + 8k = (p-1)(p-3)`).
-/

namespace OMA.P_opg_rainbow_R3_H1

open OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring

/-- The fibers of a coloring of `ZMod p` have total size `p`. -/
lemma fiber_sum (p : ℕ) [NeZero p] (col : ZMod p → Fin 4) :
    ∑ c : Fin 4, Set.ncard {x : ZMod p | col x = c} = p := by
  have h : ∀ c : Fin 4, Set.ncard {x : ZMod p | col x = c} =
      (Finset.univ.filter (fun x : ZMod p => col x = c)).card := by
    intro c
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  simp_rw [h]
  rw [← Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ) (by simp)]
  simp [ZMod.card]

theorem test_H1 : ∀ p : ℕ, 5 ≤ p → p.Prime → ∀ col : ZMod p → Fin 4, AlmostEquinumerous col →
    4 * (∑ c : Fin 4,
      Set.ncard {x : ZMod p | col x = c} * (Set.ncard {x : ZMod p | col x = c} - 1)) =
    (p - 1) * (p - 3) := by
  intro p hp5 hp col hcol
  have : NeZero p := ⟨by omega⟩
  have hsum := fiber_sum p col
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h0 := hcol 0
  have h1 := hcol 1
  have h2 := hcol 2
  have h3 := hcol 3
  simp only at h0 h1 h2 h3
  rw [Fin.sum_univ_four] at hsum ⊢
  set A := Set.ncard {x : ZMod p | col x = 0}
  set B := Set.ncard {x : ZMod p | col x = 1}
  set C := Set.ncard {x : ZMod p | col x = 2}
  set D := Set.ncard {x : ZMod p | col x = 3}
  obtain ⟨k, hk⟩ : ∃ k, (p = 4 * k + 1 ∨ p = 4 * k + 3) ∧ 1 ≤ k := ⟨p / 4, by omega, by omega⟩
  obtain ⟨hk | hk, hk1⟩ := hk
  · have e1 : p / 4 = k := by omega
    have e2 : (p + 3) / 4 = k + 1 := by omega
    rw [e1, e2] at h0 h1 h2 h3
    subst hk
    have q1 : 1 ≤ 4 * k + 1 := by omega
    have q3 : 3 ≤ 4 * k + 1 := by omega
    have q4 : 1 ≤ k + 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rw [h0, h1, h2, h3] at hsum ⊢ <;>
      first
      | omega
      | (zify [hk1, q1, q3, q4]; ring)
  · have e1 : p / 4 = k := by omega
    have e2 : (p + 3) / 4 = k + 1 := by omega
    rw [e1, e2] at h0 h1 h2 h3
    subst hk
    have q1 : 1 ≤ 4 * k + 3 := by omega
    have q3 : 3 ≤ 4 * k + 3 := by omega
    have q4 : 1 ≤ k + 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rw [h0, h1, h2, h3] at hsum ⊢ <;>
      first
      | omega
      | (zify [hk1, q1, q3, q4]; ring)

end OMA.P_opg_rainbow_R3_H1

theorem OMA.solution : OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R3.H1 :=
  OMA.P_opg_rainbow_R3_H1.test_H1
