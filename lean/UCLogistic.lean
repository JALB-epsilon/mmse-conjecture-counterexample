import UCPacket

/-! # Moving-threshold limit of the central three-site response -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Mellin

variable {h : ℝ}

def ratioKernel (N t z : ℝ) : ℝ :=
  gk 1 z 0 * Real.tanh (√t*z)^2 / (1 + Real.exp (t/2 - level N (√t*z)))

lemma ratio_inside (N : ℝ) (ht : 0 < t) (z : ℝ) :
    logisticInside N t (√t*z) = (ratioKernel N t z : ℂ) := by
  have he : Complex.exp (-((√t*z : ℝ) : ℂ)^2 / (2*(t : ℂ))) = (gk 1 z 0 : ℂ) := by
    rw [gk, Complex.ofReal_exp, ← Complex.ofReal_pow]
    congr 1
    rw [mul_pow, Real.sq_sqrt ht.le]
    have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp
    ring
  rw [logisticInside, he, den, ratioKernel]
  push_cast
  rfl

lemma ratio_bound (N t z : ℝ) : ‖ratioKernel N t z‖ ≤ gk 1 z 0 := by
  have hp := gk_pos 1 z 0
  have ht : Real.tanh (√t*z)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀
      (abs_nonneg _) (tanh_abs_le (√t*z)) 2
  rw [ratioKernel, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (ht.trans (le_add_of_nonneg_right (Real.exp_pos _).le)) hp.le

private lemma tanh_limit (hu : 0 < u) (hx : x ≠ 0) :
    Tendsto (fun N : ℝ => Real.tanh (√(N*u)*x)^2) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun N : ℝ => |√(N*u)*x|) atTop atTop := by
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const hu)).atTop_mul_const
      (abs_pos.mpr hx)
  have h₂ : Tendsto (fun N : ℝ => Real.cosh (√(N*u)*x)) atTop atTop := by
    apply tendsto_atTop_mono _ ((Real.tendsto_exp_atTop.comp h₁).atTop_div_const
      (show (0 : ℝ) < 2 by norm_num))
    intro N
    simp only [Function.comp_apply]
    rw [← Real.cosh_abs, Real.cosh_eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) zero_le_two
  have h₃ := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h₂.inv_tendsto_atTop.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero] at h₃
  refine h₃.congr' (Eventually.of_forall fun N => ?_)
  simp only [Pi.inv_apply, Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos (√(N*u)*x)
  field_simp
  linarith only [Real.cosh_sq_sub_sinh_sq (√(N*u)*x)]

private lemma exponent_low (hu : u < 2*h) (x : ℝ) :
    Tendsto (fun N : ℝ => N*u/2 - level (h*N) (√(N*u)*x)) atTop atBot := by
  refine tendsto_atBot_mono ?_ (tendsto_id.atTop_mul_const_of_neg
    (show u/2-h < 0 by linarith))
  intro N
  simp only [id_eq]
  linarith only [level_ge (h*N) (√(N*u)*x)]

private lemma exponent_high (hu : 2*h < u) (x : ℝ) :
    Tendsto (fun N : ℝ => N*u/2 - level (h*N) (√(N*u)*x)) atTop atTop := by
  let c := u/2-h
  let b := √u*|x|
  have hc : 0 < c := by unfold c; linarith
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left _ (-(b^2/(2*c)))
    (tendsto_id.atTop_mul_const (half_pos hc)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  have h₁ : |√(N*u)*x| ≤ N*c/2 + b^2/(2*c) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hN, mul_assoc]
    change √N*b ≤ _
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (c*√N-b)
    rw [sub_sq, mul_pow, Real.sq_sqrt hN] at hs
    linarith
  have h₂ := level_le (h*N) (√(N*u)*x)
  change -(b^2/(2*c)) + N * (c/2) ≤ _
  linarith only [h₁, h₂, show N*c = N*(u/2-h) by rfl]


private lemma ratio_limit (hu : 0 < u) (hne : u ≠ 2*h) (hx : x ≠ 0) :
    Tendsto (fun N : ℝ => ratioKernel (h*N) (N*u) x) atTop
      (𝓝 (gk 1 x 0 * if u < 2*h then 1 else 0)) := by
  have ht := (tanh_limit hu hx).const_mul (gk 1 x 0)
  rw [mul_one] at ht
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have he := (Real.tendsto_exp_atBot.comp (exponent_low hlt x)).const_add 1
    rw [add_zero] at he
    rw [if_pos hlt, mul_one]
    simpa only [div_one] using ht.div he one_ne_zero
  · rw [if_neg hgt.not_gt, mul_zero]
    exact ht.div_atTop (tendsto_atTop_add_const_left _ 1
      (Real.tendsto_exp_atTop.comp (exponent_high hgt x)))

theorem ratio_integral_limit (hu : 0 < u) (hne : u ≠ 2*h) :
    Tendsto (fun N : ℝ => ∫ z, ratioKernel (h*N) (N*u) z) atTop
      (𝓝 (√(2*π) * if u < 2*h then 1 else 0)) := by
  have hz0 : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff]
  have he : (∫ z : ℝ, gk 1 z 0 * if u < 2*h then 1 else 0) =
      √(2*π) * if u < 2*h then 1 else 0 := by
    rw [integral_mul_const, gk_integral zero_lt_one, Real.sqrt_one, div_one]
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => gk 1 z 0)
    (Eventually.of_forall fun N => ?_)
    (Eventually.of_forall fun N => ae_of_all _ (ratio_bound (h*N) (N*u)))
    (gk_integrable zero_lt_one 0) (hz0.mono fun _ hz => ratio_limit hu hne hz)
  apply Measurable.aestronglyMeasurable
  unfold ratioKernel level gk
  simp_rw [Real.tanh_eq]
  fun_prop

end Mellin

namespace Pattern

open Mellin
variable (p : Pattern k d)

lemma model_ratio (N : ℝ) (ht : 0 < t) :
    p.modelGain N t / ((tiny p.base N * t : ℝ) : ℂ) =
      (((∫ z : ℝ, ratioKernel N t z) / √(2*π) : ℝ) : ℂ) := by
  have hrt := Real.sqrt_pos.mpr ht
  have he : (∫ z : ℝ, logisticInside N t z) = (√t : ℂ) *
      ((∫ x : ℝ, ratioKernel N t x : ℝ) : ℂ) := by
    have h : (∫ z : ℝ, logisticInside N t z) =
        (√t : ℂ) * ∫ x : ℝ, logisticInside N t (√t*x) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hrt)]
      erw [Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hrt.ne')]
    simp_rw [h, ratio_inside N ht]
    erw [integral_complex_ofReal]
  rw [modelGain, logistic_eq, he,
    show ((t : ℂ) ^ (1/2 : ℂ)) = (√t : ℂ) by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]; norm_num,
    ← mul_assoc (√t : ℂ), ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le,
    Complex.ofReal_div, Complex.ofReal_mul]
  have hq := Complex.ofReal_ne_zero.mpr (p.tiny_pos N).ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp


def gate (h u : ℝ) : ℂ := if u < 2*h then 1 else 0

theorem model_ratio_limit {h : ℝ} (hu : 0 < u) (hne : u ≠ 2*h) :
    Tendsto (fun N : ℝ =>
      p.modelGain (h*N) ((N*u : ℝ) : ℂ) / ((tiny p.base (h*N) * (N*u) : ℝ) : ℂ))
      atTop (𝓝 (gate h u)) := by
  have ht := (ratio_integral_limit hu hne).div_const (√(2*π))
  rw [mul_comm (√(2*π)), mul_div_cancel_right₀ _ (by positivity)] at ht
  have he := (Complex.continuous_ofReal.tendsto _).comp ht
  have hq : ((if u < 2*h then 1 else 0 : ℝ) : ℂ) = gate h u := by
    unfold gate
    split <;> simp
  rw [hq] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  exact (p.model_ratio _ (mul_pos hN hu)).symm

variable {p}

private lemma regular_error (h : p.RegularAt C N) (ht : 0 < t) :
    ‖p.normalized N t - p.modelGain N t / ((tiny p.base N * t : ℝ) : ℂ)‖ ≤
      p.gainCost 1 * Real.exp (-t) + (10^10*C^5/(2*p.base.w 1)) / t := by
  have hw := p.base.pos 1 p.pos
  rw [normalized, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos (p.tiny_pos N) ht).le,
    div_le_iff₀ (mul_pos (p.tiny_pos N) ht), h.split, add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add (p.model_error_real N ht)
    (h.ordinary_bound ht)).trans_eq ?_)
  rw [tiny]
  field_simp


/-- Away from the threshold, the normalized physical response converges to
the characteristic function of the lower interval. -/
theorem normalized_limit (p : Pattern k d) {h : ℝ} (hh : 0 < h)
    (hu : 0 < u) (hne : u ≠ 2*h) :
    Tendsto (fun N : ℝ => p.normalized (h*N) (N*u)) atTop (𝓝 (gate h u)) := by
  obtain ⟨C, _, hr⟩ := p.regularAt_eventually
  have ht : Tendsto (fun N : ℝ => N*u) atTop atTop := tendsto_id.atTop_mul_const hu
  have he : Tendsto (fun N : ℝ => p.gainCost 1 * Real.exp (-(N*u)) +
      (10^10*C^5/(2*p.base.w 1)) / (N*u)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul
      (p.gainCost 1)).add ((tendsto_const_nhds (x := 10^10*C^5/(2*p.base.w 1))).div_atTop ht)
  apply (p.model_ratio_limit hu hne).congr_dist
  simp only [dist_eq_norm_sub, ← tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ he
  filter_upwards [(tendsto_id.const_mul_atTop hh).eventually hr,
    ht.eventually (eventually_gt_atTop 0)] with N hN hn
  rw [norm_sub_rev]
  exact regular_error hN hn

end Pattern
end Inverse

end MMSE
