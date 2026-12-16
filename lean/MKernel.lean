import MShift

/-! # The positive normalizer and the unique posterior mean -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}

omit [IsProbabilityMeasure μ] in
lemma kernel_product {f : ℝ → ℝ} (hf : Integrable f μ) (s y : ℝ) :
    Integrable (fun x => K s x y*f x) μ := by
  have hm : Measurable (fun x : ℝ => K s x y) :=
    by simp only [K,gaussianPDFReal,NNReal.coe_one,mul_one]; fun_prop
  exact hf.bdd_mul (c:=(√(2*π))⁻¹) (f:=fun x => K s x y) hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (K_pos _ _ _)]
    exact K_le s x y)

lemma kernel_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] (s y : ℝ) :
    Integrable (fun x => K s x y) μ ∧ 0 < ∫ x, K s x y ∂μ := by
  have hi : Integrable (fun x => K s x y) μ := by
    simpa only [mul_one] using kernel_product (integrable_const (μ:=μ) (1:ℝ)) s y
  refine ⟨hi,(integral_pos_iff_support_of_nonneg (fun x => (K_pos s x y).le) hi).mpr ?_⟩
  rw [show Function.support (fun x => K s x y) = univ from
    eq_univ_of_forall fun x => (K_pos s x y).ne',measure_univ]
  exact zero_lt_one

omit [IsProbabilityMeasure μ] in
lemma second (hi : Integrable (fun x : ℝ => x^2) μ) : MemLp (fun x : ℝ => x) 2 μ :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi

lemma posterior (hi : Integrable (fun x : ℝ => x^2) μ) (s y v : ℝ) :
    (∫ x, K s x y*(x-v) ∂μ) = 0 ↔ v = average μ s y := by
  have ha := kernel_product ((second hi).integrable (by norm_num)) s y
  obtain ⟨hb,hp⟩ := kernel_sum μ s y
  simp only [mul_sub]
  rw [integral_sub ha (hb.mul_const v),integral_mul_const,average,eq_div_iff hp.ne',
    sub_eq_zero,mul_comm v,eq_comm]

lemma cost_int (hi : Integrable (fun x : ℝ => x^2) μ) (s y v : ℝ) :
    Integrable (fun x => K s x y*(x-v)^2) μ := by
  apply kernel_product
  have hh := (second hi).sub (memLp_const v)
  exact (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh

lemma cost_nonneg (μ : Measure ℝ) (s y v : ℝ) : 0 ≤ cost μ s y v :=
  integral_nonneg fun x => mul_nonneg (K_pos s x y).le (sq_nonneg _)


end MMSE
