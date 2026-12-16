import VHFactor

/-! # Conditional moments after Gaussian input smoothing -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Heat

namespace Conditioning

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s x y v z : ℝ} {t : ℝ≥0}

lemma weighted (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => K s x y * f (x-v)) (smooth μ t)) :
    (∫ u, K s u y * f (u-v) ∂smooth μ t) =
      ∫ x, K (reduced s t) x (y/√(stretch s t)) / √(stretch s t) *
        (∫ u, f u ∂gaussianReal ((x-offset s t y v)/stretch s t) (residualVar s t)) ∂μ := by
  have hm : Measurable (fun x => K s x y * f (x-v)) :=
    ((K_cont s).measurable.comp (measurable_id.prodMk measurable_const)).mul
      (hf.comp (by fun_prop : Measurable (fun x : ℝ => x-v)))
  have ha : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  rw [smooth,Measure.conv,integrable_map_measure hm.aestronglyMeasurable
    ha.aemeasurable] at hi
  simp only [Function.comp_def] at hi
  rw [smooth,Measure.conv,integral_map ha.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun x => conditional hs t x y v hf)

lemma second_gaussian (x : ℝ) (t : ℝ≥0) :
    (∫ z, z^2 ∂gaussianReal x t) = (t:ℝ)+x^2 := by
  have hv := variance_eq_sub (memLp_id_gaussianReal' (μ:=x) (v:=t) 2 (by norm_num))
  rw [variance_id_gaussianReal] at hv
  simp only [Pi.pow_apply,id_eq,integral_id_gaussianReal] at hv
  linarith


lemma mean (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 ≤ s) (t : ℝ≥0) (y : ℝ) :
    average (smooth μ t) s y =
      (average μ (reduced s t) (y/√(stretch s t)) + √s*t*y) / stretch s t := by
  let u := y/√(stretch s t)
  let a := average μ (reduced s t) u
  let v := (a + √s*t*y) / stretch s t
  have ha := stretch_pos hs t
  have he : offset s t y v = a := by
    unfold v
    rw [offset, mul_div_cancel₀ _ ha.ne',add_sub_cancel_right]
  have hj := integrable_sq_smooth hi t
  have hv : Integrable (fun x => K s x y * (x-v)) (smooth μ t) :=
    kernel_product (((second hj).integrable (by norm_num)).sub (integrable_const v)) _ _
  symm
  rw [← (posterior hj s y v)]
  rw [weighted hs (f:=fun x => x) measurable_id' hv]
  simp only [integral_id_gaussianReal,he]
  have hz := (posterior hi (reduced s t) u a).mpr rfl
  calc
    _ = (∫ x, K (reduced s t) x u * (x-a) ∂μ) / (√(stretch s t)*stretch s t) := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact div_mul_div_comm _ _ _ _
    _ = 0 := by rw [hz,zero_div]


lemma posterior_offset (hi : Integrable (fun x : ℝ => x^2) μ)
    (hs : 0 ≤ s) (t : ℝ≥0) (y : ℝ) :
    offset s t y (average (smooth μ t) s y) =
      average μ (reduced s t) (y/√(stretch s t)) := by
  rw [offset,mean hi hs,mul_div_cancel₀ _ (stretch_pos hs t).ne',add_sub_cancel_right]

def marginal (μ : Measure ℝ) (s y : ℝ) := ∫ x, K s x y ∂μ

lemma risk_formula (hi : Integrable (fun x : ℝ => x^2) μ)
    (hs : 0 ≤ s) (t : ℝ≥0) (y : ℝ) :
    risk (smooth μ t) s y =
      ((t:ℝ) / stretch s t * marginal μ (reduced s t) (y/√(stretch s t))
        + risk μ (reduced s t) (y/√(stretch s t)) / (stretch s t)^2) / √(stretch s t) := by
  let u := y/√(stretch s t)
  let a := average μ (reduced s t) u
  let v := average (smooth μ t) s y
  have hj := cost_int (integrable_sq_smooth hi t) s y v
  rw [risk,cost,weighted (f:=fun z => z^2) hs (by fun_prop) hj]
  simp only [v,second_gaussian,posterior_offset hi hs,residualVar_coe hs]
  have hx := ((kernel_sum μ (reduced s t) u).1).const_mul ((t:ℝ)/stretch s t)
  have hy := (cost_int hi (reduced s t) u a).div_const ((stretch s t)^2)
  rw [marginal, risk, cost, ← integral_const_mul, ← integral_div,
    ← integral_add hx hy,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold a u
  ring


lemma marginal_integral (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    Integrable (marginal μ s) ∧ (∫ y, marginal μ s y) = 1 := by
  have h := (canonical hi).transform s (F:=fun _ => 1) measurable_const (integrable_const _)
  simpa only [marginal, mul_one, integral_const,probReal_univ,one_smul, eq_comm (a:=(1:ℝ))]
    using h

end Conditioning

end Heat

end MMSE
