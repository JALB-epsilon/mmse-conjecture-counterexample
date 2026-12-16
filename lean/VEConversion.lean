import VEInformation

/-! # Passing between standardized output and heat-flow entropy -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat
open Conditioning Information

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}

private lemma pdf_scaled (ht : 0 < t) (x y : ℝ) :
    gaussianPDFReal x t.toNNReal (√t*y) = K (1/t) x y / √t := by
  have hr := Real.sqrt_pos.mpr ht
  have he : √t*y-x = √t*(y-√(1/t)*x) := by
    rw [one_div,Real.sqrt_inv,mul_sub,← mul_assoc (√t),mul_inv_cancel₀ hr.ne',one_mul]
  simp only [gaussianPDFReal_def,Real.coe_toNNReal _ ht.le,K_eq]
  rw [he,mul_pow,Real.sq_sqrt ht.le,
    Real.sqrt_mul (show 0 ≤ 2*π by positivity)]
  rw [show -(t*(y-√(1/t)*x)^2)/(2*t) = -(y-√(1/t)*x)^2/2 by field_simp]
  ring

lemma density_scaled (μ : Measure ℝ) (ht : 0 < t) (y : ℝ) :
    density μ t.toNNReal (√t*y) = marginal μ (1/t) y / √t := by
  simp_rw [density,pdf_scaled ht,integral_div,marginal]

private lemma entropy_conversion (hi : Integrable (fun x : ℝ => x^2) μ) (ht : 0 < t) :
    Integrable (fun y => density μ t.toNNReal y * Real.log (density μ t.toNNReal y)) ∧
    entropy μ t = outputEntropy μ (1/t) + Real.log (√t) := by
  let s := 1/t
  let g (y : ℝ) := density μ t.toNNReal y * Real.log (density μ t.toNNReal y)
  let F (q : ℝ × ℝ) := -Real.log (density μ t.toNNReal (√t*q.2))
  have hf : Measurable F :=
    (((density_contDiff μ _).continuous.measurable.comp
      (measurable_const.mul measurable_snd)).log).neg
  have hr := Real.sqrt_pos.mpr ht
  have he : (fun p : ℝ × ℝ => F (p.1,obs Prod.fst Prod.snd s p)) =
      fun p => logLoss μ s p + Real.log (√t) := by
    funext p
    simp only [F,obs,density_scaled μ ht,logLoss,s]
    rw [Real.log_div (marginal_pos μ _ _).ne' hr.ne']
    ring
  have hj : Integrable (fun p : ℝ × ℝ => F (p.1,obs Prod.fst Prod.snd s p)) (μ.prod noise) := by
    rw [he]
    exact (logLoss_int hi _).add (integrable_const _)
  obtain ⟨h₁,h₂⟩ := (canonical hi).transform s hf hj
  have hd : (fun y => ∫ x, K s x y*F (x,y) ∂μ) = fun y => -√t*g (√t*y) := by
    funext y
    change (∫ x, K s x y*(-Real.log (density μ t.toNNReal (√t*y))) ∂μ) = _
    rw [integral_mul_const]
    change marginal μ s y * (-Real.log (density μ t.toNNReal (√t*y))) = _
    unfold g s
    rw [density_scaled μ ht]
    field_simp
  rw [hd] at h₁
  have hg : Integrable g := (integrable_comp_mul_left_iff g hr.ne').mp
    ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hr.ne')) _).mp h₁)
  refine ⟨hg,?_⟩
  change -(∫ y, g y) = _
  rw [he,hd,integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr),
    smul_eq_mul,← mul_assoc,neg_mul,mul_inv_cancel₀ hr.ne',neg_one_mul,
    integral_add (logLoss_int hi s) (integrable_const _)] at h₂
  simpa only [outputEntropy,s,integral_const,probReal_univ,one_smul] using h₂.symm

theorem entropy_integrable (hi : Integrable (fun x : ℝ => x^2) μ) (ht : 0 < t) :
    Integrable (fun y => density μ t.toNNReal y * Real.log (density μ t.toNNReal y)) :=
  (entropy_conversion hi ht).1

theorem entropy_eq (hi : Integrable (fun x : ℝ => x^2) μ) (ht : 0 < t) :
    entropy μ t = outputEntropy μ (1/t) + Real.log t / 2 :=
  (entropy_conversion hi ht).2.trans (by rw [Real.log_sqrt ht.le])

end MMSE.Heat
