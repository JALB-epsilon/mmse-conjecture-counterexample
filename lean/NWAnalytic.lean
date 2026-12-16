import NFIdentity
import NBase

/-! # Analyticity of represented Gaussian averages -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace Representation

open Metric Low
variable {μ ν : Measure ℝ} {a s d C r : ℝ} {F : ℂ → ℂ → ℂ} {l : Filter ℝ}

variable {M : ℝ → ℝ} {q : ℂ}

private lemma dominated_integrable (hM : Integrable M)
    (h : ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (q,t) ∧ ‖F q t‖ ≤ M t) :
    Integrable (fun t : ℝ => F q t) := by
  have hc : Continuous (fun t : ℝ => F q t) :=
    continuous_iff_continuousAt.mpr fun t =>
      (h t).1.continuousAt.comp (f:=fun u : ℝ => (q,(u:ℂ))) (by fun_prop)
  exact hM.mono' hc.aestronglyMeasurable (ae_of_all _ fun t => (h t).2)

/-- Differentiate under a common majorant by the Cauchy bound on a smaller disk. -/
private lemma integral_holomorphic (hM : Integrable M)
    (h : ∀ᶠ u in 𝓝 q, ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (u,t) ∧ ‖F u t‖ ≤ M t) :
    AnalyticAt ℂ (fun u => ∫ t : ℝ, F u t) q := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_nhds] with z hz
  obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp hz
  have hm := mem_closedBall_self (x:=z) hr.le
  have hd : Continuous (fun t : ℝ => Contour.firstDeriv F z t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ((hu hm t).1.fderiv.continuousAt.comp (f:=fun u : ℝ => (z,(u:ℂ)))
      (by fun_prop)).clm_apply continuousAt_const

  have hv := closedBall_subset_closedBall (x:=z) (half_le_self hr.le)
  have he (t : ℝ) (u : ℂ) (h' : u ∈ closedBall z (r/2)) :=
    Contour.hasDerivAt_firstDeriv (hu (hv h') t).1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u (t : ℝ) => F u t) (F':=fun u (t : ℝ) => Contour.firstDeriv F u t)
    (closedBall_mem_nhds z (half_pos hr)) ?_ (dominated_integrable hM (hu hm))
    hd.aestronglyMeasurable ?_ (hM.div_const (r/2)) (ae_of_all _ he)).2.differentiableAt
  · filter_upwards [closedBall_mem_nhds z hr] with u h'
    exact (dominated_integrable hM (hu h')).aestronglyMeasurable
  · filter_upwards with t
    intro u h'
    have hs : closedBall u (r/2) ⊆ closedBall z r := by
      apply closedBall_subset_closedBall'
      linarith [mem_closedBall.mp h']
    have hf : DifferentiableOn ℂ (fun v => F v t) (closedBall z r) :=
      fun v hv => (Contour.hasDerivAt_firstDeriv (hu hv t).1).differentiableAt.differentiableWithinAt
    rw [← (he t u h').deriv]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (hf.diffContOnCl_ball hs) (fun v hv => (hu (hs (sphere_subset_closedBall hv)) t).2)


def integrand (R : Representation μ) (q z : ℂ) := gauss q z * R.Q q z

private lemma gauss_norm (q : ℂ) (t : ℝ) :
    ‖gauss q t‖ = Real.exp (-(t^2/2) * q⁻¹.re) := by
  have he : -((t : ℂ)^2)/(2*q) = ((-(t^2/2) : ℝ) : ℂ) * q⁻¹ := by
    push_cast
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [gauss,he,Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma estimate_near (R : Representation μ) (ha : 0 < a) :
    ∃ M : ℝ → ℝ, Integrable M ∧ ∀ᶠ q : ℂ in 𝓝 (a:ℂ), ∀ t : ℝ,
      AnalyticAt ℂ (Function.uncurry R.integrand) (q,t) ∧ ‖R.integrand q t‖ ≤ M t := by
  obtain ⟨d,C,B,hd,hC,_,hB,h⟩ := R.control a ha.le
  have hi : B < a⁻¹/2 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2),← one_div,lt_div_iff₀ ha]
    linarith
  obtain ⟨c,hc,hc'⟩ := exists_between hi
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  have hu : ContinuousAt (fun q : ℂ => q⁻¹.re / 2) (a:ℂ) :=
    (Complex.continuous_re.continuousAt.comp (continuousAt_id.inv₀ hn)).div_const _
  have hu' : ∀ᶠ q : ℂ in 𝓝 (a:ℂ), c < q⁻¹.re/2 :=
    hu.tendsto.eventually_const_lt (by rwa [← Complex.ofReal_inv,Complex.ofReal_re])
  refine ⟨_, (integrable_exp_neg_mul_sq (sub_pos.mpr hc)).const_mul C, ?_⟩
  filter_upwards [closedBall_mem_nhds (a:ℂ) hd,eventually_ne_nhds hn,hu'] with q hq hne hq'
  intro t
  obtain ⟨ha',hb⟩ := h q (by rwa [← dist_eq_norm,← mem_closedBall]) t
  refine ⟨(Contour.gauss_analytic hne).mul ha',?_⟩
  rw [integrand,norm_mul,gauss_norm]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_right hq'.le (sq_nonneg t)])) (by linarith)

lemma integrable (R : Representation μ) (ha : 0 < a) :
    Integrable (fun t : ℝ => gauss a t * R.Q a t) := by
  obtain ⟨_,hM,h⟩ := R.estimate_near ha
  exact dominated_integrable (F:=R.integrand) hM h.self_of_nhds


private lemma root_analytic (ha : 0 < a) :
    AnalyticAt ℝ (fun s : ℝ => √(2*π*s)) a := by
  have h : AnalyticAt ℝ (fun s : ℝ => Real.log (2*π*s) * (1/2)) a :=
    ((analyticAt_log (show 0 < 2*π*a by positivity)).comp'
      (f:=fun s : ℝ => 2*π*s) (analyticAt_const.mul analyticAt_id)).mul analyticAt_const
  refine h.rexp.congr ?_
  filter_upwards [Ioi_mem_nhds ha] with s hs
  have hs' : 0 < s := hs
  rw [Function.comp_apply,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by positivity : 0 < 2*π*s)]

/-- The represented curve is real analytic at every positive parameter. -/
theorem analytic (R : Representation μ) (ha : 0 < a) : AnalyticAt ℝ (mmse μ) a := by
  obtain ⟨_,hM,h⟩ := R.estimate_near ha
  have hu := (integral_holomorphic (F:=R.integrand) hM h).re_ofReal
  refine (hu.fun_div (root_analytic ha) (by positivity)).congr ?_
  filter_upwards [Ioi_mem_nhds ha] with s hs
  have hs' : 0 < s := hs
  unfold integrand
  rw [R.formula _ hs', Complex.ofReal_re,mul_div_cancel_left₀ _ (by positivity)]

end Representation

end SamplingLaw

end MMSE
