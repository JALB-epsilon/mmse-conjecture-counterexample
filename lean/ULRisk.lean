import ULMeasure

/-! # Convergence of posterior losses for increasing clouds -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace CloudLimit

variable {P Q : ℕ → Cloud} {C M β x ε s y : ℝ} {v f : ℝ → ℝ}

variable [IsProbabilityMeasure (law P β)]

lemma Bounds.norm_limit (h : Bounds P C) (hb : 0 < β) (s y : ℝ) :
    Tendsto (fun n => β * ∑ x ∈ (P n).S, scores (P n).w s y x) atTop
      (𝓝 (∫ x, K s x y ∂law P β)) :=
  h.stage_integral hb (kernel_sum _ s y).1

lemma Bounds.center_limit (h : Bounds P C) (hb : 0 < β) (s y : ℝ) :
    Tendsto (fun n => MMSE.center (P n).S (scores (P n).w s y)) atTop
      (𝓝 (average (law P β) s y)) := by
  have hi := kernel_product ((second (h.square_integrable hb)).integrable (by norm_num)) s y
  have hn : Tendsto (fun n => β * ∑ x ∈ (P n).S, scores (P n).w s y x * x) atTop
      (𝓝 (∫ x, K s x y * x ∂law P β)) := by
    simpa only [scores,mul_assoc] using h.stage_integral hb hi
  refine (hn.div (h.norm_limit hb s y) (kernel_sum _ s y).2.ne').congr'
    (Eventually.of_forall fun n => ?_)
  exact mul_div_mul_left _ _ hb.ne'

lemma Bounds.cost_limit (h : Bounds P C) (hb : 0 < β) (s y t : ℝ) :
    Tendsto (fun n => β * atPoint (P n).S (scores (P n).w s y) t) atTop
      (𝓝 (cost (law P β) s y t)) := by
  simpa only [atPoint,scores,cost,mul_assoc] using
    h.stage_integral hb (cost_int (h.square_integrable hb) s y t)

/-- The loss at the limiting conditional mean differs from the optimal stage loss
by the normalizer times the square of the error in the stage mean. -/
lemma Bounds.risk_limit (h : Bounds P C) (hb : 0 < β) (s y : ℝ) :
    Tendsto (fun n => β * blockRisk (P n).S (P n).w s y) atTop
      (𝓝 (risk (law P β) s y)) := by
  let t := average (law P β) s y
  have he := (h.norm_limit hb s y).mul (((h.center_limit hb s y).sub_const t).pow 2)
  have hl := (h.cost_limit hb s y t).sub he
  rw [show average (law P β) s y - t = 0 from sub_self _, zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero] at hl
  refine hl.congr' <| Eventually.of_forall fun n => ?_
  dsimp only
  rw [block_complete (scores_pos (P n).pos s y), blockRisk]
  ring

lemma Bounds.risk_le (h : Bounds P C) (hb : 0 < β) (s y : ℝ) (n : ℕ) :
    β * blockRisk (P n).S (P n).w s y ≤ risk (law P β) s y := by
  let t := average (law P β) s y
  refine (mul_le_mul_of_nonneg_left (energy_min (scores_pos (P n).pos s y) t) hb.le).trans ?_
  simpa only [atPoint,scores,risk,cost,t,mul_assoc] using h.stage_le hb
    (cost_int (h.square_integrable hb) s y t)
    (fun x => mul_nonneg (K_pos s x y).le (sq_nonneg _)) n

lemma Bounds.value_limit (h : Bounds P C) (hb : 0 < β) (s : ℝ) :
    Tendsto (fun n => β * (P n).value s) atTop (𝓝 (mmse (law P β) s)) := by
  let F := fun n y => β * blockRisk (P n).S (P n).w s y
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    ((block_int (P n).pos s).const_mul β).aestronglyMeasurable
  have hle (n : ℕ) : ∀ᵐ y ∂volume, ‖F n y‖ ≤ risk (law P β) s y := by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.le (block_nn (P n).pos s y))]
    exact h.risk_le hb s y n
  have ht := tendsto_integral_of_dominated_convergence (risk (law P β) s) hmeas
    (risk_int (h.square_integrable hb) s) hle (ae_of_all _ fun y => h.risk_limit hb s y)
  simpa only [F, integral_const_mul, Cloud.value, blockMM, mmse] using ht

lemma Bounds.profile_limit (h : Bounds P C) (hb : 0 < β) (t : ℝ) :
    Tendsto (fun n => β * (P n).profile t) atTop
      (𝓝 (Real.exp t * mmse (law P β) (Real.exp t))) := by
  refine ((h.value_limit hb (Real.exp t)).const_mul (Real.exp t)).congr'
    (Eventually.of_forall fun n => ?_)
  exact mul_left_comm _ _ _

end CloudLimit

end Inverse

end MMSE
