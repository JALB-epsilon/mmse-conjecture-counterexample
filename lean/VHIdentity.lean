import VHChannel

/-! # The MMSE identity under Gaussian smoothing -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Heat

open Conditioning

/-- Adding independent centered Gaussian noise of variance t to the input reduces
the effective signal parameter by a factor of 1 + st. -/
theorem mmse_smooth {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x^2) μ) (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    mmse (smooth μ t) s = (t:ℝ)/(1+s*t) + mmse μ (s/(1+s*t))/(1+s*t)^2 := by
  let A := stretch s t
  let r := reduced s t
  let F := fun u => (t:ℝ)/A * marginal μ r u + risk μ r u / A^2
  have ha : 0 < √A := Real.sqrt_pos.mpr (stretch_pos hs t)
  have he : risk (smooth μ t) s = fun y => F (y/√A) / √A :=
    funext (risk_formula hμ hs t)
  have hm := marginal_integral hμ r
  have hj := (risk_int hμ r).div_const (A^2)
  rw [mmse,he,integral_div,Measure.integral_comp_div F,abs_of_pos ha,smul_eq_mul,
    mul_div_cancel_left₀ _ ha.ne']
  unfold F
  rw [integral_add (hm.1.const_mul _) hj,integral_const_mul,hm.2,mul_one,integral_div]
  rfl

end Heat

end MMSE
