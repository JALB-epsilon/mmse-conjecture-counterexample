import ULWeights

/-! # The normalized countably carried limit law -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace CloudLimit

variable {P Q : ℕ → Cloud} {C M β x ε s y : ℝ} {v f : ℝ → ℝ}

/-- Multiplication by a common normalizing factor is deferred until after the limit. -/
def law (P : ℕ → Cloud) (β : ℝ) : Measure ℝ :=
  Measure.sum fun x => ENNReal.ofReal (β * weight P x) • Measure.dirac x

lemma law_singleton (P : ℕ → Cloud) (β x : ℝ) :
    law P β {x} = ENNReal.ofReal (β * weight P x) := by
  rw [law,Measure.sum_apply _ (measurableSet_singleton x),tsum_eq_single x]
  · simp
  intro y hy
  simp [hy]

lemma Bounds.probability (h : Bounds P C) (hb : 0 < β) (ht : β * total P = 1) :
    IsProbabilityMeasure (law P β) := by
  constructor
  rw [law,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  have hs : HasSum (fun x => β * weight P x) 1 := by
    rw [← ht]
    exact h.summable.hasSum.mul_left β
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hb.le (h.nn x)) hs.summable,
    hs.tsum_eq,ENNReal.ofReal_one]

lemma Bounds.carried (h : Bounds P C) (β : ℝ) :
    ∃ S : Set ℝ, S.Countable ∧ law P β Sᶜ = 0 := by
  have hc := h.summable.countable_support
  refine ⟨_,hc,?_⟩
  rw [law,Measure.sum_apply _ hc.measurableSet.compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  by_cases hx : weight P x = 0
  · simp [hx]
  simp [Measure.dirac_apply,hx]

lemma Bounds.square_integrable (h : Bounds P C) (hb : 0 < β) :
    Integrable (fun x : ℝ => x^2) (law P β) := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg x)).mpr ?_⟩
  rw [law,lintegral_sum_measure]
  have hn (x : ℝ) : 0 ≤ β * weight P x := mul_nonneg hb.le (h.nn x)
  have hs : Summable (fun x => β * weight P x * x^2) := by
    simpa only [mul_assoc] using h.sq_sum.mul_left β
  simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,
    ← ENNReal.ofReal_mul (hn _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hn x) (sq_nonneg x)) hs]
  exact ENNReal.ofReal_lt_top

lemma Bounds.sum_integral (h : Bounds P C) (hb : 0 < β) (hi : Integrable f (law P β)) :
    HasSum (fun x => β * weight P x * f x) (∫ x, f x ∂law P β) := by
  have hn (x : ℝ) : 0 ≤ β * weight P x := mul_nonneg hb.le (h.nn x)
  unfold law at hi ⊢
  simpa only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hn _),smul_eq_mul]
    using hasSum_integral_measure hi

lemma Bounds.stage_integral (h : Bounds P C) (hb : 0 < β) (hi : Integrable f (law P β)) :
    Tendsto (fun n => β * ∑ x ∈ (P n).S, (P n).w x * f x) atTop
      (𝓝 (∫ x, f x ∂law P β)) :=
  h.weighted_tendsto (h.sum_integral hb hi)

lemma Bounds.stage_le (h : Bounds P C) (hb : 0 < β) (hi : Integrable f (law P β))
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    β * ∑ x ∈ (P n).S, (P n).w x * f x ≤ ∫ x, f x ∂law P β := by
  have hs := h.sum_integral hb hi
  rw [Finset.mul_sum,← hs.tsum_eq]
  refine le_trans ?_ (hs.summable.sum_le_tsum (P n).S fun x _ =>
    mul_nonneg (mul_nonneg hb.le (h.nn x)) (hf x))
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.le n x) hb.le) (hf x)

end CloudLimit

end Inverse

end MMSE
