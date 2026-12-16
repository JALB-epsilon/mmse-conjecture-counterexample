import VADensity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Entire extension of bounded Gaussian mixtures -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {z : ℂ} {b R : ℝ}

private def wave (b : ℝ) (z : ℂ) (x : ℝ) := Complex.exp (-(b:ℂ)*(z-x)^2)

private def waveD (b : ℝ) (z : ℂ) (x : ℝ) :=
  wave b z x * (-(b:ℂ) * (2*(z-x)))

private lemma wave_deriv (b : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun z => wave b z x) (waveD b z x) z := by
  have hd := ((((hasDerivAt_id' z).sub_const (x:ℂ)).pow 2).const_mul (-(b:ℂ))).cexp
  norm_num at hd
  simpa only [waveD,wave,neg_mul,mul_neg] using hd

private lemma wave_norm (b : ℝ) (z : ℂ) (x : ℝ) :
    ‖wave b z x‖ = Real.exp (b*z.im^2) / Real.exp (b*(z.re-x)^2) := by
  rw [wave,Complex.norm_exp,← Real.exp_sub]
  congr 1
  simp only [sq,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.neg_re,
    Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private lemma scalar_bound (hb : 0 ≤ b) (hr : 0 ≤ R) (x : ℝ) :
    b*(2*(|x|+R)) ≤ Real.exp (b*x^2) * (1 + b*(1+2*R)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b*x^2)) (by positivity))
  have hx : 2*|x| ≤ x^2+1 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  nlinarith only [mul_le_mul_of_nonneg_left hx hb,
    show 0 ≤ b*x^2*(b*(1+2*R)) by positivity,zero_le_one (α:=ℝ)]

private lemma waveD_bound (hb : 0 ≤ b) (hz : |z.im| ≤ R) (x : ℝ) :
    ‖waveD b z x‖ ≤ Real.exp (b*R^2) * (1 + b*(1+2*R)) := by
  have hR := (abs_nonneg z.im).trans hz
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show z.im^2 ≤ R^2 by rw [← sq_abs]; gcongr) hb)
  have hn : ‖z-x‖ ≤ |z.re-x| + R := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact add_le_add le_rfl hz
  rw [waveD,norm_mul,norm_mul,norm_mul,wave_norm,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hb,show ‖(2:ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (Real.exp (b*R^2) / Real.exp (b*(z.re-x)^2)) *
        (Real.exp (b*(z.re-x)^2) * (1 + b*(1+2*R))) :=
      mul_le_mul (div_le_div_of_nonneg_right he (Real.exp_nonneg _))
        (le_trans (by gcongr) (scalar_bound hb hR (z.re-x))) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ (Real.exp_pos _).ne']

private lemma wave_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (hb : 0 ≤ b) (z : ℂ) :
    Integrable (wave b z) μ := by
  refine (integrable_const (Real.exp (b*z.im^2))).mono' (by unfold wave; fun_prop) ?_
  exact ae_of_all _ fun x => by
    rw [wave_norm]
    exact div_le_self (Real.exp_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))

private lemma integral_wave_diff (μ : Measure ℝ) [IsProbabilityMeasure μ] (hb : 0 ≤ b)
    (z : ℂ) : DifferentiableAt ℂ (fun w => ∫ x, wave b w x ∂μ) z := by
  let R := |z.im|+1
  have hu : {w : ℂ | |w.im| ≤ R} ∈ 𝓝 z :=
    (Complex.continuous_im.abs.continuousAt (x:=z)).preimage_mem_nhds
      (Iic_mem_nhds (by unfold R; linarith))
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=wave b) (F':=waveD b) hu
    (Eventually.of_forall fun _ => by unfold wave; fun_prop)
    (wave_int μ hb z) (by unfold waveD wave; fun_prop)
    (ae_of_all _ (fun x _ hw => waveD_bound hb (show _ ≤ R from hw) x))
    (integrable_const (Real.exp (b*R^2) * (1 + b*(1+2*R))))
    (ae_of_all _ fun x w _ => wave_deriv b w x)
  exact hh.2.differentiableAt

/-- The density of the smoothed law extends to an entire function. -/
def extension (μ : Measure ℝ) (t : ℝ≥0) (z : ℂ) :=
  (((√(2*π*t))⁻¹ : ℝ):ℂ) * ∫ x, wave (1/(2*t)) z x ∂μ

lemma analytic_extension (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ≥0) (z : ℂ) :
    AnalyticAt ℂ (extension μ t) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  exact Eventually.of_forall fun w =>
    (integral_wave_diff μ (show 0 ≤ 1/(2*(t:ℝ)) by positivity) w).const_mul _

lemma extension_real (μ : Measure ℝ) (t : ℝ≥0) (y : ℝ) :
    extension μ t y = (density μ t y : ℂ) := by
  rw [extension,density,← integral_complex_ofReal]
  erw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [gaussianPDFReal,wave]
  push_cast
  congr 2
  ring

theorem analytic_density (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ≥0) (y : ℝ) :
    AnalyticAt ℝ (density μ t) y := by
  have ha := (analytic_extension μ t (y:ℂ)).re_ofReal
  simpa only [extension_real,Complex.ofReal_re] using ha

end MMSE.Heat
