import ZRigidity

/-! # The rescaled Gaussian integral near zero -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Primitive

variable {F : ℂ → ℂ → ℂ} {d s y : ℝ}

def localIntegral (F : ℂ → ℂ → ℂ) (d s : ℝ) :=
  ∫ t : ℝ in -d..d, gauss s t * F s t

private def scaled (F : ℂ → ℂ → ℂ) (d s : ℝ) :=
  (band d s).indicator (fun y : ℝ => (Real.exp (-(1/2)*y^2) : ℂ) * F s (√s*y:ℝ))

private lemma rescale (F : ℂ → ℂ → ℂ) (hd : 0 < d) (hs : 0 < s) :
    localIntegral F d s / (√s : ℂ) = ∫ y : ℝ, scaled F d s y := by
  let g := (Icc (-d) d).indicator (fun t : ℝ => gauss s t * F s t)
  have he : scaled F d s = fun y => g (√s*y) := by
    funext y
    have hw : gauss s (↑(√s*y) : ℂ) = (Real.exp (-(1/2)*y^2) : ℂ) := by
      rw [real_weight,mul_pow,Real.sq_sqrt hs.le]
      congr 2
      field_simp
    by_cases hy : y ∈ band d s
    · have hy' : √s*y ∈ Icc (-d) d := hy
      simp only [scaled,g,indicator_of_mem hy,indicator_of_mem hy',hw]
    · have hy' : √s*y ∉ Icc (-d) d := hy
      simp only [scaled,g,indicator_of_notMem hy,indicator_of_notMem hy']
  rw [he,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs))]
  rw [localIntegral, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  erw [Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]

private lemma scaled_mem (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ d/2) (hy : y ∈ band d s) :
    ((s:ℂ), (↑(√s*y):ℂ)) ∈ closedBall (0:ℂ) (d/2) ×ˢ closedBall (0:ℂ) d := by
  exact ⟨mem_closedBall_zero_iff.mpr ((Complex.norm_of_nonneg hs.le).trans_le hs'),
    lift_interval hd le_rfl (by rwa [uIcc_of_le (by linarith : -d ≤ d)])⟩

private lemma scaled_meas (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ d/2)
    (h : ContinuousOn (Function.uncurry F) (closedBall (0:ℂ) (d/2) ×ˢ closedBall (0:ℂ) d)) :
    AEStronglyMeasurable (scaled F d s) volume := by
  rw [scaled,aestronglyMeasurable_indicator_iff (band_meas d s)]
  apply ContinuousOn.aestronglyMeasurable _ (band_meas d s)
  exact (show Continuous (fun u : ℝ => (Real.exp (-(1/2)*u^2) : ℂ)) by fun_prop).continuousOn.mul
    (h.comp (f := fun y : ℝ => ((s:ℂ),(↑(√s*y) : ℂ))) (by fun_prop)
      (fun _ hy => scaled_mem hd hs hs' hy))

private lemma scaled_point (hd : 0 < d)
    (h : ContinuousOn (Function.uncurry F) (closedBall (0:ℂ) (d/2) ×ˢ closedBall (0:ℂ) d))
    (y : ℝ) :
    Tendsto (fun s => scaled F d s y) (𝓝[>] 0)
      (𝓝 ((Real.exp (-(1/2)*y^2):ℂ) * F 0 0)) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun s : ℝ => √s*y) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((Real.continuous_sqrt.tendsto 0).mul_const y).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  have ht := hs.ofReal.prodMk_nhds hy.ofReal
  simp only [Complex.ofReal_zero] at ht
  have hF := h.continuousAt (prod_mem_nhds (closedBall_mem_nhds _ (half_pos hd))
    (closedBall_mem_nhds _ hd))
  refine ((hF.tendsto.comp ht).const_mul _).congr' ?_
  filter_upwards [hy (Icc_mem_nhds (neg_lt_zero.mpr hd) hd)] with s hs
  rw [scaled,indicator_of_mem (show y ∈ band d s from hs)]
  rfl

/-- Rescaling t by √s gives the standard Gaussian integral times the value of the germ. -/
theorem gaussian_limit (hd : 0 < d)
    (h : ContinuousOn (Function.uncurry F) (closedBall (0:ℂ) (d/2) ×ˢ closedBall (0:ℂ) d)) :
    Tendsto (fun s : ℝ => localIntegral F d s / (√s:ℂ)) (𝓝[>] 0)
      (𝓝 ((√(2*π):ℂ) * F 0 0)) := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).exists_bound_of_continuousOn h
  have hm : ∀ᶠ s : ℝ in 𝓝[>] 0, AEStronglyMeasurable (scaled F d s) volume := by
    filter_upwards [small (half_pos hd)] with s hs
    exact scaled_meas hd hs.1 hs.2 h
  have hb : ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ᵐ y : ℝ, ‖scaled F d s y‖ ≤ Real.exp (-(1/2)*y^2) * C := by
    filter_upwards [small (half_pos hd)] with s hs
    filter_upwards with y
    by_cases hy : y ∈ band d s
    · rw [scaled,indicator_of_mem hy,norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hC _ (scaled_mem hd hs.1 hs.2 hy)) (Real.exp_pos _).le
    · rw [scaled,indicator_of_notMem hy,norm_zero]
      have hc : 0 ≤ C := (norm_nonneg _).trans (hC (0,0)
        ⟨mem_closedBall_self (half_pos hd).le,mem_closedBall_self hd.le⟩)
      positivity
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (f := fun y : ℝ => (Real.exp (-(1/2)*y^2):ℂ) * F 0 0) _ hm hb
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).mul_const C)
    (ae_of_all _ (scaled_point hd h))
  erw [integral_mul_const, integral_complex_ofReal, integral_gaussian,
    show π/(1/2) = 2*π by ring] at hlim
  exact hlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (rescale F hd hs).symm)

end Primitive

end Low

end MMSE
