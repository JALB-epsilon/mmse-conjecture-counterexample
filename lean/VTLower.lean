import VARegular

/-! # A common Gaussian lower bound near the standard normal law -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Heat

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ≥0}

lemma density_lower (hi : Integrable (fun x : ℝ => x^2) μ)
    (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = 1-t)
    (ht : 1/2 ≤ (t:ℝ)) (hu : (t:ℝ) ≤ 1) (y : ℝ) :
    (t:ℝ) * gaussianPDFReal 0 t y ≤ density μ t y := by
  have hp : 0 < (t:ℝ) := by linarith
  let F := fun x : ℝ => (2*y*x-x^2)/(2*t)+1
  have hj := ((second hi).integrable (by norm_num)).const_mul (2*y)
  have hf : Integrable F μ := ((hj.sub hi).div_const _).add (integrable_const _)
  have hl : (t:ℝ) ≤ ∫ x, F x ∂μ := by
    unfold F
    erw [integral_add ((hj.sub hi).div_const (2*(t:ℝ))) (integrable_const _),integral_div,
      integral_sub hj hi,integral_const_mul (2*y) (fun x : ℝ => x),hm,hv,
      integral_const,probReal_univ,one_smul]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2*(t:ℝ)-1 by linarith)]
  refine (mul_le_mul_of_nonneg_right hl (gaussianPDFReal_nonneg 0 t y)).trans ?_
  rw [←integral_mul_const]
  apply integral_mono (hf.mul_const _) (pdf_integrable μ t y)
  intro x
  refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((2*y*x-x^2)/(2*t)))
    (gaussianPDFReal_nonneg 0 t y)).trans_eq ?_
  simp only [gaussianPDFReal_def,sub_zero]
  rw [mul_left_comm,←Real.exp_add]
  congr 2
  ring

lemma reference_lower (ht : 0 < (t:ℝ)) (hu : (t:ℝ) ≤ 1) (y : ℝ) :
    (t:ℝ) * gaussianPDFReal 0 t y ≤ gaussianPDFReal 0 1 y := by
  simp only [gaussianPDFReal_def, NNReal.coe_one,mul_one,sub_zero]
  rw [←mul_assoc,Real.sqrt_mul (by positivity : 0 ≤ 2*π)]
  have h : (t:ℝ) ≤ √(t:ℝ) :=
    (Real.le_sqrt ht.le ht.le).mpr (by nlinarith)
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · field_simp
    exact h
  apply Real.exp_le_exp.mpr
  field_simp
  nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hu)]

lemma common_mass {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {f : ℝ → ℝ}
    (ht : 0 < t) (he : ρ = volume.withDensity (fun y => ENNReal.ofReal (f y)))
    (hb : ∀ y, (t:ℝ)*gaussianPDFReal 0 t y ≤ f y) {A : Set ℝ} (hA : MeasurableSet A) :
    (t:ℝ)*(gaussianReal 0 t).real A ≤ ρ.real A := by
  have h : ENNReal.ofReal (t:ℝ) * gaussianReal 0 t A ≤ ρ A := by
    rw [he,withDensity_apply _ hA,gaussianReal_apply _ ht.ne',
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (fun y => by
      rw [gaussianPDF,←ENNReal.ofReal_mul t.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hb y))
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal t.coe_nonneg] using
    ENNReal.toReal_mono (measure_ne_top _ _) h

theorem close_to_normal (hi : Integrable (fun x : ℝ => x^2) μ)
    (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = 1-t)
    (ht : 1/2 ≤ (t:ℝ)) (hu : (t:ℝ) ≤ 1) (A : Set ℝ) (hA : MeasurableSet A) :
    |(smooth μ t).real A - (gaussianReal 0 1).real A| ≤ 1-t := by
  have hp : 0 < (t:ℝ) := by linarith
  have h₁ {B : Set ℝ} (hB : MeasurableSet B) :=
    common_mass (show 0 < t from hp) (smooth_eq_withDensity μ hp) (density_lower hi hm hv ht hu) hB
  have h₂ {B : Set ℝ} (hB : MeasurableSet B) :=
    common_mass (show 0 < t from hp) (gaussianReal_of_var_ne_zero 0 one_ne_zero)
      (reference_lower hp hu) hB
  have f := h₁ hA.compl
  have g := h₂ hA.compl
  rw [measureReal_compl hA,measureReal_compl hA,probReal_univ,probReal_univ] at f g
  exact abs_le.mpr ⟨by linarith [h₁ hA],by linarith [h₂ hA]⟩

end Heat

end MMSE
