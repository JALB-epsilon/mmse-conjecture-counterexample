import ZCContour

/-! # Even moments from a rapidly decreasing contour integral -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Contour

variable {F : ℂ → ℂ → ℂ} {H : ℂ → ℂ} {c : ℂ} {R : ℝ}

lemma tendsto_complex_inv_atTop :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero

lemma analytic_zero_of_exp {J : ℂ → ℂ} {b C : ℝ} (ha : AnalyticAt ℂ J 0)
    (hb : 0 < b) (he : ∀ᶠ t : ℝ in atTop, ‖J (t : ℂ)⁻¹‖ ≤ C * Real.exp (-b * t)) :
    J =ᶠ[𝓝 0] 0 := by
  by_contra h
  obtain ⟨n, g, hg, hne, heq⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  have ht : Tendsto (fun t : ℝ => C * (t ^ n * Real.exp (-b * t))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n b hb).const_mul C
  have hlim : Tendsto (fun t : ℝ => g (t : ℂ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
    filter_upwards [he, tendsto_complex_inv_atTop.eventually heq,
      eventually_gt_atTop (0 : ℝ)] with t het hgt ht'
    have hcast : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
    have e : g (t : ℂ)⁻¹ = (t : ℂ)^n * J (t : ℂ)⁻¹ := by
      rw [hgt, sub_zero, smul_eq_mul, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero n hcast)]
    rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht',
      mul_left_comm C]
    exact mul_le_mul_of_nonneg_left het (pow_nonneg ht'.le _)
  exact hne (tendsto_nhds_unique
    (hg.continuousAt.tendsto.comp tendsto_complex_inv_atTop) hlim)

/-- Taylor coefficients in the reciprocal parameter encode the even contour moments. -/
def kernel (H : ℂ → ℂ) (n : ℕ) (u z : ℂ) :=
  Complex.exp (u * (z^2 / 2)) * ((z^2 / 2)^n * H z)

def transform (c : ℂ) (R : ℝ) (H : ℂ → ℂ) (n : ℕ) (u : ℂ) :=
  ∮ z in C(c,R), kernel H n u z

lemma kernel_analytic {z : ℂ} (hh : AnalyticAt ℂ H z) (n : ℕ) (u : ℂ) :
    AnalyticAt ℂ (Function.uncurry (kernel H n)) (u, z) := by
  have hq : AnalyticAt ℂ (fun x : ℂ × ℂ => x.2 ^ 2 / 2) (u,z) :=
    (analyticAt_snd.fun_pow 2).div_const
  exact (analyticAt_fst.mul hq).cexp.mul
    ((hq.pow n).mul (hh.comp (f := Prod.snd) analyticAt_snd))

lemma transform_analytic (hR : 0 ≤ R) (hh : AnalyticOnNhd ℂ H (sphere c R))
    (n : ℕ) (u : ℂ) : AnalyticAt ℂ (transform c R H n) u :=
  analyticAt_circle (F := kernel H n) hR (fun z hz => kernel_analytic (hh z hz) n u)

lemma deriv_transform (hR : 0 ≤ R) (hh : AnalyticOnNhd ℂ H (sphere c R))
    (n : ℕ) : deriv (transform c R H n) = transform c R H (n + 1) := by
  funext u
  refine (hasDerivAt_circle_of_deriv (F := kernel H n) (G := kernel H (n+1) u) hR
    (fun z hz => kernel_analytic (hh z hz) n u) ?_).deriv
  intro z _
  refine ((((hasDerivAt_id' u).mul_const (z^2 / 2)).cexp).mul_const
    ((z^2 / 2)^n * H z)).congr_deriv ?_
  simp only [kernel, pow_succ', one_mul, mul_assoc]

lemma even_moments (hR : 0 ≤ R) (hh : AnalyticOnNhd ℂ H (sphere c R))
    (hz : transform c R H 0 =ᶠ[𝓝 0] 0) (n : ℕ) :
    (∮ z in C(c,R), z^(2*n) * H z) = 0 := by
  have vanish (m : ℕ) : transform c R H m =ᶠ[𝓝 0] 0 := by
    induction m with
    | zero => exact hz
    | succ m ih =>
      rw [← deriv_transform hR hh m]
      simpa using ih.deriv
  calc
    _ = 2^n * transform c R H n 0 := by
      rw [transform, ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hR ?_
      intro z _
      simp only [kernel, zero_mul, Complex.exp_zero, one_mul, pow_mul, div_pow]
      field_simp
    _ = 0 := by rw [(vanish n).eq_of_nhds, Pi.zero_apply, mul_zero]

lemma gauss_neg_real (t : ℝ) (z : ℂ) :
    gauss (-(t : ℂ)) z = Complex.exp ((t : ℂ)⁻¹ * (z^2 / 2)) := by
  unfold gauss
  rw [mul_neg, neg_div_neg_eq, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
  ring_nf

lemma circle_gauss_bound (c : ℂ) (R : ℝ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∀ z ∈ sphere c R, ‖gauss (-(t : ℂ)) z‖ ≤ B := by
  let f (x : ℂ × ℂ) := Complex.exp (x.1 * (x.2^2 / 2))
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_sphere c R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨B, ?_⟩
  filter_upwards [tendsto_complex_inv_atTop.eventually
    (closedBall_mem_nhds (0 : ℂ) zero_lt_one)] with t ht
  intro z hz
  rw [gauss_neg_real]
  exact hB ((t : ℂ)⁻¹, z) ⟨ht, hz⟩

lemma weighted_remainder_bound {t : ℝ} {A : ℂ} {B E : ℝ} (hR : 0 ≤ R) (ht : 0 < t)
    (ha : ∀ z ∈ sphere c R, AnalyticAt ℂ (Function.uncurry F) (-(t : ℂ),z))
    (hv : Vanish F (-(t : ℂ)) c R)
    (hh : AnalyticOnNhd ℂ H (sphere c R))
    (hb : ∀ z ∈ sphere c R, ‖gauss (-(t : ℂ)) z‖ ≤ B)
    (he : ∀ z ∈ sphere c R, ‖A * F (-(t : ℂ)) z - H z‖ ≤ E) :
    ‖transform c R H 0 (t : ℂ)⁻¹‖ ≤ 2 * π * R * (B * E) := by
  let G (z : ℂ) := A * (gauss (-(t : ℂ)) z * F (-(t : ℂ)) z)
  let K := kernel H 0 (t : ℂ)⁻¹
  have haG : AnalyticOnNhd ℂ G (sphere c R) := by
    intro z hz
    exact analyticAt_const.mul
      (((gauss_analytic (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne'))).mul
        (ha z hz)).comp (f := fun w => (-(t : ℂ), w)) (analyticAt_const.prod analyticAt_id))
  have haK : AnalyticOnNhd ℂ K (sphere c R) := by
    intro z hz
    exact (kernel_analytic (hh z hz) 0 (t : ℂ)⁻¹).comp
      (f := fun w => ((t : ℂ)⁻¹, w)) (analyticAt_const.prod analyticAt_id)
  have hG : (∮ z in C(c,R), G z) = 0 := by
    unfold G
    unfold Vanish at hv
    rw [circleIntegral.integral_const_mul, hv, mul_zero]
  have heq : ‖transform c R H 0 (t : ℂ)⁻¹‖ = ‖∮ z in C(c,R), G z - K z‖ := by
    rw [circleIntegral.integral_sub (haG.continuousOn.circleIntegrable hR)
      (haK.continuousOn.circleIntegrable hR), hG, zero_sub, norm_neg]
    rfl
  rw [heq]
  refine circleIntegral.norm_integral_le_of_norm_le_const hR (fun z hz => ?_)
  have e : G z - K z = gauss (-(t : ℂ)) z * (A * F (-(t : ℂ)) z - H z) := by
    simp only [G, K, kernel, pow_zero, one_mul, ← gauss_neg_real]
    ring
  rw [e, norm_mul]
  exact mul_le_mul (hb z hz) (he z hz) (norm_nonneg _) ((norm_nonneg _).trans (hb z hz))

lemma even_moments_of_limit {a : ℝ} (hR : 0 ≤ R)
    (ha : ∀ t : ℝ, 0 < t → ∀ z ∈ sphere c R,
      AnalyticAt ℂ (Function.uncurry F) (-(t : ℂ), z))
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, Vanish F (-(t : ℂ)) c R)
    (hh : AnalyticOnNhd ℂ H (sphere c R))
    (he : ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ z ∈ sphere c R,
      ‖(Real.exp (a*t) : ℂ) * F (-(t : ℂ)) z - H z‖ ≤ C * Real.exp (-b*t)) :
    ∀ n : ℕ, (∮ z in C(c,R), z^(2*n) * H z) = 0 := by
  obtain ⟨b, hb, C, he⟩ := he
  obtain ⟨B, hB⟩ := circle_gauss_bound c R
  refine even_moments hR hh (analytic_zero_of_exp
    (C := 2 * π * R * (B * C)) (transform_analytic hR hh 0 0) hb ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hB, he] with t ht hBt het
  rw [mul_assoc (2 * π * R), mul_assoc B]
  exact weighted_remainder_bound hR ht (ha t ht)
    (vanish_propagates hR ha hv t ht) hh hBt het

end Contour

end Low

end MMSE
