import HCAIntegral

/-! # Uniform control of the complex posterior moments -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric Low

namespace Positive

variable (A : Model) {s : ℝ} {u : ℂ}

private def weight (A : Model) (u : ℂ) (y : ℝ) :=
  ∑ x ∈ A.S, ‖A.tilt u y x‖

private lemma tilt_form (u : ℂ) (x y : ℝ) :
    A.tilt u y x = (A.p x : ℂ) * Complex.exp (((x*y : ℝ) : ℂ) - u * ((x^2/2 : ℝ) : ℂ)) := by
  rw [Model.tilt]
  push_cast
  ring_nf

private lemma tilt_magnitude (u : ℂ) (y : ℝ) {x : ℝ} (hx : x ∈ A.S) :
    ‖A.tilt u y x‖ = A.p x * Real.exp (x*y - u.re * (x^2/2)) := by
  rw [tilt_form, norm_mul, Complex.norm_of_nonneg (A.mass_pos x hx).le, Complex.norm_exp]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero]

private lemma tilt_real (u : ℂ) (y : ℝ) {x : ℝ} (hx : x ∈ A.S) :
    (A.tilt u y x).re = ‖A.tilt u y x‖ * Real.cos (u.im * (x^2/2)) := by
  rw [tilt_form, norm_mul, Complex.norm_of_nonneg (A.mass_pos x hx).le, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    mul_zero, zero_add, zero_sub, Real.cos_neg, mul_assoc]

private lemma weight_pos (u : ℂ) (y : ℝ) : 0 < weight A u y := by
  refine Finset.sum_pos (fun x hx => ?_) ⟨A.R, A.right⟩
  rw [tilt_magnitude A u y hx]
  exact mul_pos (A.mass_pos x hx) (Real.exp_pos _)

private lemma weight_bound (hu : 0 ≤ u.re) (y : ℝ) :
    weight A u y ≤ Real.exp (A.R * |y|) := by
  calc
    _ ≤ ∑ x ∈ A.S, A.p x * Real.exp (A.R * |y|) := by
      refine Finset.sum_le_sum (fun x hx => ?_)
      rw [tilt_magnitude A u y hx]
      apply mul_le_mul_of_nonneg_left _ (A.mass_pos x hx).le
      rw [Real.exp_le_exp]
      refine (sub_le_self _ (mul_nonneg hu (by positivity))).trans ?_
      exact (le_abs_self (x*y)).trans ((abs_mul x y).le.trans
        (mul_le_mul_of_nonneg_right (A.bound x hx) (abs_nonneg y)))
    _ = _ := by rw [← Finset.sum_mul, A.total, one_mul]

private lemma moment_bound (u : ℂ) (y : ℝ) (k : ℕ) :
    ‖A.moment k u y‖ ≤ weight A u y * A.R^k := by
  rw [weight, Finset.sum_mul, Model.moment]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (A.bound x hx) k) (norm_nonneg _)

private def Sector (A : Model) (u : ℂ) :=
  ∀ x ∈ A.S, 1/2 < Real.cos (u.im * (x^2/2))

private lemma sector_near (s : ℝ) : ∀ᶠ u in 𝓝 (s : ℂ), Sector A u := by
  unfold Sector
  apply (eventually_all_finset A.S).mpr
  intro x _
  have hc : Continuous (fun u : ℂ => Real.cos (u.im * (x^2/2))) := by fun_prop
  exact (hc.tendsto _).eventually_const_lt (by norm_num)

private lemma denominator_bound (h : Sector A u) (y : ℝ) :
    weight A u y ≤ 2 * ‖A.moment 0 u y‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two)
  simp only [weight, Model.moment, pow_zero, mul_one, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [tilt_real A u y hx]
  nlinarith [mul_le_mul_of_nonneg_left (h x hx).le (norm_nonneg (A.tilt u y x))]

private lemma denominator_ne (h : Sector A u) (y : ℝ) : A.moment 0 u y ≠ 0 := by
  have hp := weight_pos A u y
  have he := denominator_bound A h y
  exact norm_pos_iff.mp (by linarith)

private lemma cost_bound (h : Sector A u) (y : ℝ) :
    ‖A.cost u y‖ ≤ 3 * A.R^2 * weight A u y := by
  have hdiv : ‖A.moment 1 u y‖^2 / ‖A.moment 0 u y‖ ≤ 2 * A.R^2 * weight A u y := by
    rw [div_le_iff₀ (norm_pos_iff.mpr (denominator_ne A h y))]
    have h₁ := moment_bound A u y 1
    rw [pow_one] at h₁
    calc
      _ ≤ (weight A u y * A.R)^2 := pow_le_pow_left₀ (norm_nonneg _) h₁ _
      _ = A.R^2 * weight A u y * weight A u y := by ring
      _ ≤ A.R^2 * weight A u y * (2 * ‖A.moment 0 u y‖) :=
        mul_le_mul_of_nonneg_left (denominator_bound A h y)
          (mul_nonneg (sq_nonneg _) (weight_pos A u y).le)
      _ = _ := by ring
  rw [Model.cost]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_pow]
  exact (add_le_add (moment_bound A u y 2) hdiv).trans_eq (by ring)

/-- The real integration variable remains fixed as the signal parameter varies. -/
def integrand (A : Model) (u z : ℂ) := gauss u z * A.cost u z

private lemma gauss_magnitude (u : ℂ) (y : ℝ) :
    ‖gauss u y‖ = Real.exp (-(y^2/2) * u⁻¹.re) := by
  have he : -((y : ℂ)^2) / (2*u) = ((-(y^2/2) : ℝ) : ℂ) * u⁻¹ := by
    push_cast
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [gauss, he, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma absorb_linear {b : ℝ} (hb : 0 < b) (h : 4*b ≤ u⁻¹.re) (y : ℝ) :
    -(y^2/2) * u⁻¹.re + A.R * |y| ≤ A.R^2 / (4*b) + -b * y^2 := by
  have ht : A.R * |y| - b * y^2 ≤ A.R^2 / (4*b) := by
    rw [le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (A.R - 2*b*|y|)
    rw [sub_sq, mul_pow (2*b), sq_abs] at hs
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg y)]

private lemma integrand_bound {b : ℝ} (hb : 0 < b) (hu : 0 < u.re)
    (hi : 4*b ≤ u⁻¹.re) (h : Sector A u) (y : ℝ) :
    ‖integrand A u y‖ ≤
      (3 * A.R^2 * Real.exp (A.R^2 / (4*b))) * Real.exp (-b*y^2) := by
  rw [integrand, norm_mul]
  calc
    _ ≤ ‖gauss u y‖ * (3 * A.R^2 * Real.exp (A.R * |y|)) :=
      mul_le_mul_of_nonneg_left ((cost_bound A h y).trans
        (mul_le_mul_of_nonneg_left (weight_bound A hu.le y) (by positivity))) (norm_nonneg _)
    _ = 3 * A.R^2 * Real.exp (-(y^2/2) * u⁻¹.re + A.R * |y|) := by
      rw [gauss_magnitude, Real.exp_add]
      ring
    _ ≤ 3 * A.R^2 * Real.exp (A.R^2 / (4*b) + -b * y^2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (absorb_linear A hb hi y)) (by positivity)
    _ = _ := by rw [Real.exp_add, mul_assoc (3 * A.R^2)]

private lemma moment_analytic (u z : ℂ) (k : ℕ) :
    AnalyticAt ℂ (Function.uncurry (A.moment k)) (u, z) := by
  simp only [Function.uncurry_def, Model.moment, Model.tilt]
  refine Finset.analyticAt_fun_sum _ ?_
  intro x _
  have h : AnalyticAt ℂ
      (fun v : ℂ × ℂ => (x : ℂ)*v.2 - v.1*(x : ℂ)^2/2) (u, z) :=
    (analyticAt_const.mul analyticAt_snd).sub (analyticAt_fst.mul analyticAt_const).div_const
  exact (analyticAt_const.mul h.cexp).mul analyticAt_const

private lemma integrand_analytic (hu : 0 < u.re) (h : Sector A u) (y : ℝ) :
    AnalyticAt ℂ (Function.uncurry (integrand A)) (u, y) := by
  have hn : u ≠ 0 := fun e => hu.ne' (by rw [e, Complex.zero_re])
  exact (Contour.gauss_analytic hn).mul
    ((moment_analytic A u y 2).sub (((moment_analytic A u y 1).pow 2).div
      (moment_analytic A u y 0) (denominator_ne A h y)))

/-- The unnormalized MMSE integral extends holomorphically near a positive signal level. -/
lemma integral_analytic (hs : 0 < s) :
    AnalyticAt ℂ (fun u => ∫ y : ℝ, integrand A u y) (s : ℂ) := by
  let b := s⁻¹/8
  have hb : 0 < b := by unfold b; positivity
  have hr : ∀ᶠ u in 𝓝 (s : ℂ), 0 < u.re :=
    (Complex.continuous_re.tendsto _).eventually_const_lt hs
  have hc : ContinuousAt (fun u : ℂ => u⁻¹.re) (s : ℂ) :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_id.inv₀ (Complex.ofReal_ne_zero.mpr hs.ne'))
  have hi : ∀ᶠ u in 𝓝 (s : ℂ), 4*b < u⁻¹.re := by
    apply hc.tendsto.eventually_const_lt
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
    unfold b
    linarith [inv_pos.mpr hs]
  refine analytic_integral ((integrable_exp_neg_mul_sq hb).const_mul
    (3 * A.R^2 * Real.exp (A.R^2 / (4*b)))) ?_
  filter_upwards [hr, hi, sector_near A s] with u hur hui h
  exact fun y => ⟨integrand_analytic A hur h y, integrand_bound A hb hur hui.le h y⟩

end Positive

end MMSE
