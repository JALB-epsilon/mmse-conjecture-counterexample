import UDisproof
import UScale

/-! # Standardized countably supported laws with a common MMSE at every nonnegative signal level -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

theorem centered_failure :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∀ s ≥ 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,he,hn,A,B,hA,hB,ha,hb⟩ := countable_failure
  let a := ∫ x, x ∂μ
  let b := ∫ x, x ∂ν
  obtain ⟨A',hA',ha'⟩ := recenter_carrier hA ha a
  obtain ⟨B',hB',hb'⟩ := recenter_carrier hB hb b
  refine ⟨recenter μ a,recenter ν b,inferInstance,inferInstance,recenter_square hi a,
    recenter_square hj b,recenter_mean hi,recenter_mean hj,?_,mt recenter_pull hn,
    A',B',hA',hB',ha',hb'⟩
  intro s hs
  rw [recenter_mmse hi,recenter_mmse hj,to_zero hi hj he s hs]

theorem normalized_failure :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ s ≥ 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',he,hn,A,B,hA,hB,ha,hb⟩ := centered_failure
  have h0 := he 0 le_rfl
  rw [zero_input μ hm,zero_input ν hm'] at h0
  have hp : 0 < ∫ x, x^2 ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg (fun x => sq_nonneg x)) fun h => hn ?_
    refine ⟨0,1,Or.inl rfl,?_⟩
    simp only [zero_add,one_mul,Measure.map_id',zero_mass hi h.symm,zero_mass hj (h.trans h0).symm]
  let a := (√(∫ x, x^2 ∂μ))⁻¹
  have hpa : 0 < a := by unfold a; positivity
  have hu : a^2 * (∫ x, x^2 ∂μ) = 1 := by
    unfold a
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  obtain ⟨A',hA',ha'⟩ := dilate_carrier hA ha a
  obtain ⟨B',hB',hb'⟩ := dilate_carrier hB hb a
  refine ⟨dilate μ a,dilate ν a,inferInstance,inferInstance,dilate_square hi a,
    dilate_square hj a,dilate_mean hm a,dilate_mean hm' a,?_,?_,?_,mt (dilate_pull hpa) hn,
    A',B',hA',hB',ha',hb'⟩
  · rw [←zero_input _ (dilate_mean hm a),dilate_mmse hi hpa,mul_zero,zero_input μ hm,hu]
  · rw [←zero_input _ (dilate_mean hm' a),dilate_mmse hj hpa,mul_zero,zero_input ν hm',←h0,hu]
  intro s hs
  rw [dilate_mmse hi hpa,dilate_mmse hj hpa,he _ (mul_nonneg (sq_nonneg a) hs)]

end Inverse

end MMSE
