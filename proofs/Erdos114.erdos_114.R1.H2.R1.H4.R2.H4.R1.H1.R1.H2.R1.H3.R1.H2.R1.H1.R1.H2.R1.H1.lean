import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Take `p, q ∈ S` realising the diameter `d = |p - q|` (compactness), and let `c = (p + q) / 2`.
The parallelogram law gives `|c|² + (d/2)² = 1`. For `w ∈ S`, both `|w - p|` and `|w - q|` are at
most `d`. In coordinates along `c` and its normal, with `S2 = |c|²`, `X = ⟪w, c⟫`, `Y = ⟪w, c⊥⟫`,
`Bp = ⟪p, c⊥⟫` (so `⟪q, c⊥⟫ = -Bp`), these say `X S2 ± Y Bp ≥ (2 S2 - 1) S2`, while
`X² + Y² = S2`, `Bp² = S2 - S2²` and `S2 ≥ 9/25` (from `d ≤ 8/5`). If `X < S2` then either
`|X| ≤ S2`, forcing `|Y Bp| ≥ Bp²` and hence `X ≥ S2`, or `X < -S2`, forcing `3 S2 < 1`.
So `X ≥ S2`, which is exactly `|w - c|² ≤ (d/2)²`.
-/

namespace OMA.Erdos114DiscAux

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Core algebra in coordinates adapted to the chord: `X = ⟪w, c⟫`, `Y = ⟪w, c⊥⟫`,
`S2 = ‖c‖²`, `Bp = ⟪p, c⊥⟫`. -/
theorem core (X Y Bp S2 : ℝ) (hS2pos : 0 < S2) (hS2lo : 9 / 25 ≤ S2)
    (hXY : X ^ 2 + Y ^ 2 = S2) (hBp2 : Bp ^ 2 = S2 - S2 ^ 2)
    (hA' : (2 * S2 - 1) * S2 ≤ X * S2 + Y * Bp)
    (hB' : (2 * S2 - 1) * S2 ≤ X * S2 - Y * Bp) : S2 ≤ X := by
  by_contra hlt
  have hlt' : X < S2 := lt_of_not_ge hlt
  rcases le_or_gt (-S2) X with h1 | h1
  · have hX2 : X ^ 2 ≤ S2 ^ 2 := sq_le_sq' h1 hlt'.le
    have hY2 : Bp ^ 2 ≤ Y ^ 2 := by linarith
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = X * S2 - (2 * S2 - 1) * S2 := ⟨_, rfl⟩
    have hK1 : Y * Bp ≤ K := by linarith
    have hK2 : -K ≤ Y * Bp := by linarith
    have hK0 : 0 ≤ K := by linarith
    have hKsq : (Y * Bp) ^ 2 ≤ K ^ 2 := sq_le_sq' hK2 hK1
    have hKB : (Bp ^ 2) ^ 2 ≤ K ^ 2 := by
      calc (Bp ^ 2) ^ 2 = Bp ^ 2 * Bp ^ 2 := by ring
        _ ≤ Y ^ 2 * Bp ^ 2 := mul_le_mul_of_nonneg_right hY2 (sq_nonneg _)
        _ = (Y * Bp) ^ 2 := by ring
        _ ≤ K ^ 2 := hKsq
    have hKge : Bp ^ 2 ≤ K := (pow_le_pow_iff_left₀ (sq_nonneg Bp) hK0 two_ne_zero).mp hKB
    have h5 : S2 * S2 ≤ X * S2 := by nlinarith
    have h6 : S2 ≤ X := le_of_mul_le_mul_right h5 hS2pos
    exact hlt h6
  · have h2 : X * S2 < -S2 * S2 := mul_lt_mul_of_pos_right h1 hS2pos
    have h3 : (2 * S2 - 1) * S2 ≤ X * S2 := by linarith
    have h4 : 3 * S2 * S2 < 1 * S2 := by linarith
    have h5 : 3 * S2 < 1 := (mul_lt_mul_iff_of_pos_right hS2pos).mp h4
    linarith

/-- The planar inequality behind the lemma, in coordinates: if `w`, `p`, `q` lie on the unit
circle, `w` is within `|p - q| ≤ 8/5` of both `p` and `q`, then `w` lies in the disc with
diameter `pq`. -/
theorem key_ineq (w1 w2 p1 p2 q1 q2 : ℝ) (hw : w1 ^ 2 + w2 ^ 2 = 1) (hp : p1 ^ 2 + p2 ^ 2 = 1)
    (hq : q1 ^ 2 + q2 ^ 2 = 1)
    (hwp : (w1 - p1) ^ 2 + (w2 - p2) ^ 2 ≤ (p1 - q1) ^ 2 + (p2 - q2) ^ 2)
    (hwq : (w1 - q1) ^ 2 + (w2 - q2) ^ 2 ≤ (p1 - q1) ^ 2 + (p2 - q2) ^ 2)
    (hD : (p1 - q1) ^ 2 + (p2 - q2) ^ 2 ≤ 64 / 25) :
    (w1 - (p1 + q1) / 2) ^ 2 + (w2 - (p2 + q2) / 2) ^ 2 ≤
      ((p1 - q1) ^ 2 + (p2 - q2) ^ 2) / 4 := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = (p1 + q1) / 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, c2 = (p2 + q2) / 2 := ⟨_, rfl⟩
  rw [← hc1, ← hc2]
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = c1 ^ 2 + c2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = w1 * c1 + w2 * c2 := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = w2 * c1 - w1 * c2 := ⟨_, rfl⟩
  obtain ⟨Bp, hBpdef⟩ : ∃ Bp : ℝ, Bp = p2 * c1 - p1 * c2 := ⟨_, rfl⟩
  have hS2 : S2 = 1 - ((p1 - q1) ^ 2 + (p2 - q2) ^ 2) / 4 := by
    rw [hS2def, hc1, hc2]
    linear_combination (hp + hq) / 2
  have hpc : p1 * c1 + p2 * c2 = S2 := by
    rw [hS2def, hc1, hc2]
    linear_combination (hp - hq) / 4
  have hqc : q1 * c1 + q2 * c2 = S2 := by
    rw [hS2def, hc1, hc2]
    linear_combination (hq - hp) / 4
  have hqx : q2 * c1 - q1 * c2 = -Bp := by
    rw [hBpdef, hc1, hc2]
    ring
  have hwp_in : (w1 * p1 + w2 * p2) * S2 = X * S2 + Y * Bp := by
    have h : (w1 * p1 + w2 * p2) * S2 = X * (p1 * c1 + p2 * c2) + Y * Bp := by
      rw [hS2def, hXdef, hYdef, hBpdef]
      ring
    rw [hpc] at h
    exact h
  have hwq_in : (w1 * q1 + w2 * q2) * S2 = X * S2 - Y * Bp := by
    have h : (w1 * q1 + w2 * q2) * S2 =
        X * (q1 * c1 + q2 * c2) + Y * (q2 * c1 - q1 * c2) := by
      rw [hS2def, hXdef, hYdef]
      ring
    rw [hqc, hqx] at h
    linarith
  have hXY : X ^ 2 + Y ^ 2 = S2 := by
    have h : X ^ 2 + Y ^ 2 = (w1 ^ 2 + w2 ^ 2) * S2 := by
      rw [hXdef, hYdef, hS2def]
      ring
    rw [h, hw, one_mul]
  have hBp2 : Bp ^ 2 = S2 - S2 ^ 2 := by
    have h : (p1 * c1 + p2 * c2) ^ 2 + Bp ^ 2 = (p1 ^ 2 + p2 ^ 2) * S2 := by
      rw [hBpdef, hS2def]
      ring
    rw [hpc, hp, one_mul] at h
    linarith
  have hD' : (p1 - q1) ^ 2 + (p2 - q2) ^ 2 = 4 - 4 * S2 := by linarith
  have hS2lo : 9 / 25 ≤ S2 := by linarith
  have hS2pos : 0 < S2 := by linarith
  have e1 : (w1 - p1) ^ 2 + (w2 - p2) ^ 2 =
      (w1 ^ 2 + w2 ^ 2) + (p1 ^ 2 + p2 ^ 2) - 2 * (w1 * p1 + w2 * p2) := by ring
  have e2 : (w1 - q1) ^ 2 + (w2 - q2) ^ 2 =
      (w1 ^ 2 + w2 ^ 2) + (q1 ^ 2 + q2 ^ 2) - 2 * (w1 * q1 + w2 * q2) := by ring
  rw [e1, hw, hp, hD'] at hwp
  rw [e2, hw, hq, hD'] at hwq
  have hA : 2 * S2 - 1 ≤ w1 * p1 + w2 * p2 := by linarith
  have hB : 2 * S2 - 1 ≤ w1 * q1 + w2 * q2 := by linarith
  have hA' : (2 * S2 - 1) * S2 ≤ X * S2 + Y * Bp := by
    rw [← hwp_in]
    exact mul_le_mul_of_nonneg_right hA hS2pos.le
  have hB' : (2 * S2 - 1) * S2 ≤ X * S2 - Y * Bp := by
    rw [← hwq_in]
    exact mul_le_mul_of_nonneg_right hB hS2pos.le
  have hX : S2 ≤ X := core X Y Bp S2 hS2pos hS2lo hXY hBp2 hA' hB'
  have hgoal : (w1 - c1) ^ 2 + (w2 - c2) ^ 2 = 1 - 2 * X + S2 := by
    rw [hXdef, hS2def]
    linear_combination hw
  rw [hgoal, hD']
  linarith

end OMA.Erdos114DiscAux

open OMA.Erdos114DiscAux in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro S hS hne hunit hdiam
  -- a pair of points realising the diameter
  obtain ⟨⟨p, q⟩, hz, hzmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_dist.continuousOn : ContinuousOn (fun z : ℂ × ℂ => dist z.1 z.2) (S ×ˢ S))
  obtain ⟨hp, hq⟩ := hz
  have hmax : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist p q := fun x hx y hy =>
    isMaxOn_iff.mp hzmax (x, y) ⟨hx, hy⟩
  have hdiam_eq : Metric.diam S = dist p q :=
    le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg hmax)
      (Metric.dist_le_diam_of_mem hS.isBounded hp hq)
  rw [hdiam_eq] at hdiam ⊢
  have hunit2 : ∀ z ∈ S, z.re ^ 2 + z.im ^ 2 = 1 := by
    intro z hz
    rw [← norm_sq_eq, hunit z hz, one_pow]
  have hpq2 : dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
    rw [Complex.dist_eq, norm_sq_eq, Complex.sub_re, Complex.sub_im]
  have hhalf : (dist p q / 2) ^ 2 = ((p.re - q.re) ^ 2 + (p.im - q.im) ^ 2) / 4 := by
    rw [div_pow, hpq2]
    norm_num
  have hfar : ∀ w ∈ S, ∀ x ∈ S, (w.re - x.re) ^ 2 + (w.im - x.im) ^ 2 ≤
      (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
    intro w hw x hx
    have h := pow_le_pow_left₀ dist_nonneg (hmax w hw x hx) 2
    rw [hpq2, Complex.dist_eq, norm_sq_eq, Complex.sub_re, Complex.sub_im] at h
    exact h
  have hD : (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 ≤ 64 / 25 := by
    rw [← hpq2]
    have := pow_le_pow_left₀ dist_nonneg hdiam 2
    norm_num at this
    linarith
  have hc_re : ((p + q) / 2).re = (p.re + q.re) / 2 := by simp
  have hc_im : ((p + q) / 2).im = (p.im + q.im) / 2 := by simp
  refine ⟨(p + q) / 2, ?_, ?_⟩
  · rw [norm_sq_eq, hc_re, hc_im, hhalf]
    linear_combination (hunit2 p hp + hunit2 q hq) / 2
  · intro w hw
    have key := key_ineq w.re w.im p.re p.im q.re q.im (hunit2 w hw) (hunit2 p hp)
      (hunit2 q hq) (hfar w hw p hp) (hfar w hw q hq) hD
    have hsq : ‖w - (p + q) / 2‖ ^ 2 ≤ (dist p q / 2) ^ 2 := by
      rw [norm_sq_eq, Complex.sub_re, Complex.sub_im, hc_re, hc_im, hhalf]
      exact key
    have h0 : 0 ≤ dist p q / 2 := by positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp hsq
