import UNormalized
import VARegular
import VHIdentity

/-! # A pair with positive entire densities after a common Gaussian smoothing -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

open Heat

theorem heat_failure (t : ℝ≥0) (ht : t < 1) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ s ≥ 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧
      ∃ P Q : Measure ℝ, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
        μ = smooth P t ∧ ν = smooth Q t ∧
        (∫ x, x ∂P) = 0 ∧ (∫ x, x ∂Q) = 0 ∧
        Integrable (fun x : ℝ => x^2) P ∧ Integrable (fun x : ℝ => x^2) Q ∧
        (∫ x, x^2 ∂P) = 1-t ∧ (∫ x, x^2 ∂Q) = 1-t ∧
        ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ P Aᶜ = 0 ∧ Q Bᶜ = 0 := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',he,hn,A,B,hA,hB,hc,hd⟩ := normalized_failure
  let a := √(1-(t:ℝ))
  have h₀ : (t:ℝ) < 1 := by exact_mod_cast ht
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr h₀)
  have hu : a^2 = 1-(t:ℝ) := Real.sq_sqrt (sub_nonneg.mpr h₀.le)
  let P := dilate μ a
  let Q := dilate ν a
  have p := dilate_square hi a
  have q := dilate_square hj a
  have hp : (∫ x, x^2 ∂P) = 1-t := by
    unfold P
    rw [←zero_input _ (dilate_mean hm a),dilate_mmse hi ha,mul_zero,zero_input μ hm,hv,mul_one,hu]
  have hq : (∫ x, x^2 ∂Q) = 1-t := by
    unfold Q
    rw [←zero_input _ (dilate_mean hm' a),dilate_mmse hj ha,mul_zero,zero_input ν hm',hv',mul_one,hu]
  obtain ⟨A',hA',hc'⟩ := dilate_carrier hA hc a
  obtain ⟨B',hB',hd'⟩ := dilate_carrier hB hd a
  refine ⟨smooth P t,smooth Q t,inferInstance,inferInstance,integrable_sq_smooth p t,
    integrable_sq_smooth q t,centered_smooth p (dilate_mean hm a) t,
    centered_smooth q (dilate_mean hm' a) t,?_,?_,?_,
    fun h => hn (dilate_pull ha (congruent_of_smooth h)),P,Q,inferInstance,inferInstance,rfl,rfl,
    dilate_mean hm a,dilate_mean hm' a,p,q,hp,hq,A',B',hA',hB',hc',hd'⟩
  · rw [second_smooth p,hp,sub_add_cancel]
  · rw [second_smooth q,hq,sub_add_cancel]
  intro s hs
  rw [mmse_smooth p t hs,mmse_smooth q t hs]
  rw [dilate_mmse hi ha,dilate_mmse hj ha,he _ (by positivity)]

end Inverse

end MMSE
