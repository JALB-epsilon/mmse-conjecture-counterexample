import NFHolomorphic

/-! # Growth of normalized truncations and their real-axis decay -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Low

namespace Truncation

open Metric Primitive
variable {l : Filter ℝ} {F : ℂ → ℂ → ℂ} {U : Set ℂ}
variable {s : ℂ} {d C R B D K x y : ℝ} {n : ℕ}

lemma weight_ratio {t : ℝ} (hd : 0 < d) (hs : ‖s‖ = d/2) (ht : t^2 ≤ R^2) :
    ‖gauss s t / gauss s R‖ ≤ Real.exp (R^2/d) := by
  rw [gauss,gauss,← Complex.exp_sub,Complex.norm_exp,Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [← sub_div,neg_sub_neg,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_sub,norm_div,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht),
    norm_mul,Complex.norm_ofNat,hs,show 2*(d/2) = d by ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hd.le

lemma norm_boundary (hd : 0 < d) (hC : 0 < C) (hR : 0 < R)
    (hD : ∀ q : ℂ, ‖q‖ ≤ d → ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (q,t) ∧
      ‖F q t‖ ≤ C * Real.exp (C*t^2))
    (hs : ‖s‖ = d/2) :
    ‖normalized F R s‖ ≤ 2*C*R * Real.exp ((C+1/d)*R^2) := by
  have hu (t : ℝ) (ht : t ∈ uIoc (-R) R) :
      ‖gauss s t * F s t / gauss s R‖ ≤ C * Real.exp ((C+1/d)*R^2) := by
    rw [uIoc_of_le (by linarith)] at ht
    have ht' := sq_le_sq' ht.1.le ht.2
    rw [mul_div_right_comm,norm_mul]
    refine (mul_le_mul (weight_ratio hd hs ht') (hD s (by linarith) t).2
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by
        rw [show R^2/d = 1/d*R^2 by ring]
        linarith [mul_le_mul_of_nonneg_left ht' hC.le])) hC.le
  unfold normalized truncated
  erw [← intervalIntegral.integral_div]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hu).trans_eq ?_
  rw [abs_of_pos (by linarith : 0 < R - -R)]
  ring


lemma small_parameters (hd : 0 < d) (hc : 0 < C) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ d/2 ∧ C + 1/d + 1 ≤ 1/(2*x) := by
  have hD : 0 < 2*(C+1/d+1) := by positivity
  filter_upwards [small (half_pos hd),small (one_div_pos.mpr hD)] with x hx hx'
  have hp := hx.1
  refine ⟨hp,hx.2,(le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith [(le_div_iff₀ hD).mp hx'.2]

theorem truncation_decay [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hf : Flat l F)
    (he : ∀ s z, F s (-z) = F s z) (hd : 0 < d) (hC : 0 < C)
    (hD : ∀ q : ℂ, ‖q‖ ≤ d → ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (q,t) ∧
      ‖F q t‖ ≤ C * Real.exp (C*t^2))
    (hx : 0 < x) (hs : x ≤ d/2) (hb : C + 1/d + 1 ≤ 1/(2*x)) (hR : 0 < R) :
    ‖truncated F R x‖ ≤ 2*C*R * Real.exp (-R^2) := by
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  have hn := norm_inside hl hf he hd hR (fun q hq t => (hD q hq t).1)
    (fun q hq => norm_boundary hd hC hR hD hq)
    ((Complex.norm_of_nonneg hx.le).trans_le hs) hx'
  rw [normalized,norm_div,div_le_iff₀ (norm_pos_iff.mpr (weight_ne _ _)), real_weight,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  refine hn.trans ?_
  rw [mul_assoc _ (Real.exp _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [show -R^2/(2*x) = -(1/(2*x))*R^2 by ring]
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg R)]

end Truncation

end Low

end MMSE
