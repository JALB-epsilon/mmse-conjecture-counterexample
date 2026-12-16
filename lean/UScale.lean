import UCenter
import UContinuity

/-! # Dilation covariance and the variance at zero -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma zero_input (μ : Measure ℝ) [IsProbabilityMeasure μ] (hm : (∫ x, x ∂μ) = 0) :
    mmse μ 0 = ∫ x, x^2 ∂μ := by
  have hk (x y : ℝ) : K 0 x y = K 0 0 y := by simp [K_eq]
  have hv (y : ℝ) : average μ 0 y = 0 := by
    simp only [average,hk]
    rw [integral_const_mul _ (fun x : ℝ => x),hm,mul_zero,zero_div]
  simp only [mmse,risk,MMSE.cost,hv,hk,sub_zero,integral_const_mul,integral_mul_const,
    K_integral,one_mul]

def dilate (μ : Measure ℝ) (a : ℝ) : Measure ℝ := μ.map (fun x => a*x)

instance dilate_prob (a : ℝ) : IsProbabilityMeasure (dilate μ a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

omit [IsProbabilityMeasure μ] in
lemma dilate_mean (hm : (∫ x, x ∂μ) = 0) (a : ℝ) :
    (∫ x, x ∂dilate μ a) = 0 := by
  rw [dilate,integral_map (by fun_prop) (by fun_prop),integral_const_mul,hm,mul_zero]

omit [IsProbabilityMeasure μ] in
lemma dilate_square (hi : Integrable (fun x : ℝ => x^2) μ) (a : ℝ) :
    Integrable (fun x : ℝ => x^2) (dilate μ a) := by
  rw [dilate,integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def,mul_pow] using hi.const_mul (a^2)

lemma dilate_cost (μ : Measure ℝ) {a : ℝ} (ha : 0 < a) (s y v : ℝ) :
    MMSE.cost (dilate μ a) s y (a*v) = a^2 * MMSE.cost μ (a^2*s) y v := by
  have hk : Measurable (fun x : ℝ => K s x y*(x-a*v)^2) := by
    simp only [K_eq]
    fun_prop
  rw [MMSE.cost,MMSE.cost,dilate,integral_map (by fun_prop) hk.aestronglyMeasurable,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [K_eq,K_eq,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le,
    show √s*(a*x)=a*√s*x by ring,←mul_sub,mul_pow]
  ring

lemma dilate_mmse (hi : Integrable (fun x : ℝ => x^2) μ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    mmse (dilate μ a) s = a^2 * mmse μ (a^2*s) := by
  rw [mmse,mmse,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  apply le_antisymm
  · exact (minimum (dilate_square hi a) _ _ (a*average μ (a^2*s) y)).trans_eq
      (dilate_cost μ ha s y _)
  · let v := average (dilate μ a) s y
    have h := mul_le_mul_of_nonneg_left (minimum hi (a^2*s) y (v/a)) (sq_nonneg a)
    rw [←dilate_cost μ ha,mul_div_cancel₀ _ ha.ne'] at h
    exact h

lemma zero_mass (hi : Integrable (fun x : ℝ => x^2) μ) (hz : (∫ x, x^2 ∂μ) = 0) :
    μ = Measure.dirac 0 := by
  have h : (fun x : ℝ => x) =ᵐ[μ] (fun _ => (0:ℝ)) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg x) hi).mp hz]
      with x hx using sq_eq_zero_iff.mp hx
  simpa only [Measure.map_id',Measure.map_const,measure_univ,one_smul] using Measure.map_congr h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma dilate_pull {a : ℝ} (ha : 0 < a) (hc : congruent (dilate μ a) (dilate ν a)) :
    congruent μ ν := by
  obtain ⟨c,r,hr,h⟩ := hc
  refine ⟨c/a,r,hr,?_⟩
  unfold dilate at h
  have h' := congrArg (Measure.map (fun y : ℝ => y/a)) h
  rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h'
  rw [show (fun y : ℝ => y/a) ∘ (fun x => a*x) = id by
    funext x
    exact mul_div_cancel_left₀ x ha.ne',Measure.map_id] at h'
  rw [h']
  congr 1
  funext x
  simp only [Function.comp_apply]
  field_simp

omit [IsProbabilityMeasure μ] in
lemma dilate_carrier {A : Set ℝ} (hA : A.Countable) (ha : μ Aᶜ = 0) (a : ℝ) :
    ∃ B : Set ℝ, B.Countable ∧ dilate μ a Bᶜ = 0 := by
  let f := fun x : ℝ => a*x
  refine ⟨f '' A,hA.image f,?_⟩
  rw [dilate,Measure.map_apply (by fun_prop) (hA.image f).measurableSet.compl]
  exact measure_mono_null (fun x h hx => h (mem_image_of_mem f hx)) ha

end Inverse

end MMSE
