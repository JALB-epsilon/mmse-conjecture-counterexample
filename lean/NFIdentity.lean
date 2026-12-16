import NFMaximum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Flat Gaussian averages vanish on a positive interval -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Low

namespace Truncation

open Metric Primitive
variable {l : Filter ℝ} {F : ℂ → ℂ → ℂ} {U : Set ℂ}
variable {s : ℂ} {d C R B D K x y : ℝ} {n : ℕ}

lemma integrable_real (hd : 0 < d) (hC : 0 < C)
    (hD : ∀ q : ℂ, ‖q‖ ≤ d → ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (q,t) ∧
      ‖F q t‖ ≤ C * Real.exp (C*t^2))
    (hx : 0 < x) (hs : x ≤ d/2) (hb : C + 1/d + 1 ≤ 1/(2*x)) :
    Integrable (fun t : ℝ => gauss x t * F x t) := by
  have hn : ‖(x:ℂ)‖ ≤ d := (Complex.norm_of_nonneg hx.le).trans_le (by linarith)
  have hc : Continuous (fun t : ℝ => F x t) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hD x hn t).1.continuousAt.comp (f:=fun u : ℝ => ((x:ℂ),(u:ℂ))) (by fun_prop)
  refine ((integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)).const_mul C).mono'
    (((gauss_cont x).comp Complex.continuous_ofReal).mul hc).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_mul,real_weight,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (hD x hn t).2 (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  rw [show -t^2/(2*x) = -(1/(2*x))*t^2 by ring]
  have hb' : C + 1 ≤ 1/(2*x) := by linarith [one_div_pos.mpr hd]
  linarith [mul_le_mul_of_nonneg_right hb' (sq_nonneg t)]

lemma whole_line_zero (hC : 0 < C)
    (hi : Integrable (fun t : ℝ => gauss x t * F x t))
    (h : ∀ R : ℝ, 0 < R → ‖truncated F R x‖ ≤ 2*C*R * Real.exp (-R^2)) :
    (∫ t : ℝ, gauss x t * F x t) = 0 := by
  have ht : Tendsto (fun R : ℝ => truncated F R x) atTop
      (𝓝 (∫ t : ℝ, gauss x t * F x t)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hl : Tendsto (fun R : ℝ => 2*C*(R * Real.exp (-R))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)).const_mul (2*C)
  refine tendsto_nhds_unique ht (tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hR' : 0 < R := by linarith
  refine (h _ hR').trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

end Truncation

open Truncation

/-- For an even integrand with a common complex parameter disk and Gaussian
growth along the real axis, flatness on any filter approaching zero from the
right forces exact vanishing on a whole interval of positive variances. -/
theorem flat_identity {l : Filter ℝ} [l.NeBot] {F : ℂ → ℂ → ℂ} {d C : ℝ}
    (hl : l ≤ 𝓝[>] 0) (hf : Flat l F) (he : ∀ s z, F s (-z) = F s z)
    (hd : 0 < d) (hC : 0 < C)
    (hD : ∀ q : ℂ, ‖q‖ ≤ d → ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (q,t) ∧
      ‖F q t‖ ≤ C * Real.exp (C*t^2)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (∫ t : ℝ, gauss s t * F s t) = 0 := by
  filter_upwards [small_parameters hd hC] with s hs
  obtain ⟨hp,hu,hb⟩ := hs
  exact whole_line_zero hC (integrable_real hd hC hD hp hu hb)
    (fun _ hr => truncation_decay hl hf he hd hC hD hp hu hb hr)

end Low

end MMSE
