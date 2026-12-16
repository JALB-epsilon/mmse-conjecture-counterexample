import UFSetup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Horizontal contour displacement with an exponential majorant -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

open Complex (I)

variable {θ a b y : ℝ} {F : ℂ → ℂ}

lemma abs_segment {t : ℝ} (ht : t ∈ uIcc 0 y) : |t| ≤ |y| := by
  rcases mem_uIcc.mp ht with ⟨ht,hh⟩|⟨hh,ht⟩
  · exact abs_le_abs_of_nonneg ht hh
  rw [abs_of_nonpos ht]
  exact (neg_le_neg hh).trans (neg_le_abs _)

lemma boundary (hF : ∀ z : ℂ, |z.im| ≤ |y| → DifferentiableAt ℂ F z) (R : ℝ) :
    ((∫ x : ℝ in -R..R, F x) - (∫ x : ℝ in -R..R, F (x + y*I))) +
      I * (∫ v : ℝ in 0..y, F (R+v*I)) - I * (∫ v : ℝ in 0..y, F (↑(-R:ℝ)+v*I)) = 0 := by
  let z := ((-R:ℝ) : ℂ)
  let w := (R:ℂ) + y*I
  have hd : DifferentiableOn ℂ F (Complex.re ⁻¹' uIcc z.re w.re ∩ Complex.im ⁻¹' uIcc z.im w.im) := by
    intro v hv
    apply DifferentiableAt.differentiableWithinAt
    exact hF v (abs_segment (by simpa [z,w] using hv.2))
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w
    (fun p hp => hd p ⟨hp.1,hp.2⟩)
  simpa [z,w,smul_eq_mul] using h

lemma side {g : ℝ → ℝ} (hg : Tendsto (fun R => |g R|) atTop atTop)
    (hb : ∀ z : ℂ, |z.im| ≤ |y| → ‖F z‖ ≤ b * Real.exp (-|z.re|)) :
    Tendsto (fun R : ℝ => ∫ v : ℝ in 0..y, F (↑(g R) + v*I)) atTop (𝓝 0) := by
  apply squeeze_zero_norm
    (a := fun R => (b * Real.exp (-|g R|)) * |y-0|)
  · intro R
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    simpa using hb (↑(g R) + v*I) (by simpa using abs_segment (uIoc_subset_uIcc hv))
  simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul b).mul_const |y-0|)

lemma exp_abs_integral : (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  rw [integral_comp_abs (f:=fun x => Real.exp (-x)),integral_exp_neg_Ioi_zero,mul_one]

lemma exp_abs_int : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  by_contra h
  exact (by norm_num : (2:ℝ) ≠ 0) (exp_abs_integral.symm.trans (integral_undef h))

lemma line_int {g : ℝ → ℂ} (hg : Continuous g)
    (hb : ∀ x : ℝ, ‖g x‖ ≤ b * Real.exp (-|x|)) : Integrable g :=
  (exp_abs_int.const_mul b).mono' hg.aestronglyMeasurable (ae_of_all _ hb)

lemma line_bound {g : ℝ → ℂ} (hg : Continuous g)
    (hb : ∀ x : ℝ, ‖g x‖ ≤ b * Real.exp (-|x|)) : ‖∫ x, g x‖ ≤ b*2 := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (line_int hg hb).norm (exp_abs_int.const_mul b) hb).trans ?_)
  rw [integral_const_mul,exp_abs_integral]


lemma horizontal (hF : ∀ z : ℂ, |z.im| ≤ |y| → DifferentiableAt ℂ F z)
    (hb : ∀ z : ℂ, |z.im| ≤ |y| → ‖F z‖ ≤ b * Real.exp (-|z.re|)) :
    (∫ x : ℝ, F x) = ∫ x : ℝ, F (x+y*I) := by
  have hi : Integrable (fun x : ℝ => F x) := by
    apply line_int (b:=b)
    · exact continuous_iff_continuousAt.mpr fun x =>
        (hF x (by simp)).continuousAt.comp (f:=Complex.ofReal) Complex.continuous_ofReal.continuousAt
    exact fun x => hb x (by simp)
  have hj : Integrable (fun x : ℝ => F (x+y*I)) := by
    apply line_int (b:=b)
    · exact continuous_iff_continuousAt.mpr fun x =>
        (hF (x+y*I) (by simp)).continuousAt.comp (f:=fun v : ℝ => v+y*I) (by fun_prop)
    exact fun x => by simpa using hb (x+y*I) (by simp)
  have h0 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have h1 := intervalIntegral_tendsto_integral hj tendsto_neg_atTop_atBot tendsto_id
  have hp := side (g:=id) tendsto_abs_atTop_atTop hb
  have hn := side (g:=Neg.neg) (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot) hb
  have h := ((h0.sub h1).add (hp.const_mul I)).sub (hn.const_mul I)
  have he := tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
    (Eventually.of_forall (boundary hF))
  simpa [sub_eq_zero] using he

end Inverse

end MMSE
