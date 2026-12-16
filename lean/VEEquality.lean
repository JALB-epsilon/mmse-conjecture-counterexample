import VEEntropy
import UContinuity
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Integral I–MMSE and agreement of heat-flow entropies -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal Interval
namespace MMSE.Heat
open Information

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma output_cont (hi : Integrable (fun x : ℝ => x^2) μ)
    {s : ℝ} (hs : 0 ≤ s) : ContinuousAt (outputEntropy μ) s := by
  rcases hs.eq_or_lt with h|h
  · subst s
    exact outputEntropy_cont_zero hi
  exact (outputEntropy_deriv hi h).continuousAt

/-- The difference of the entropies at heat time t is half the signed area
between the MMSE curves from zero to reciprocal time. -/
theorem entropy_sub_eq_integral (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) {t : ℝ} (ht : 0 < t) :
    entropy μ t - entropy ν t =
      (1/2 : ℝ) * ∫ s in (0 : ℝ)..(1/t), mmse μ s - mmse ν s := by
  let F := outputEntropy μ - outputEntropy ν
  let f (s : ℝ) := (1/2 : ℝ) * (mmse μ s - mmse ν s)
  have hc : ContinuousOn F (Icc 0 (1/t)) := fun _ hx =>
    ((output_cont hi hx.1).sub (output_cont hj hx.1)).continuousWithinAt
  have hd : ∀ s ∈ Ioo (0:ℝ) (1/t), HasDerivAt F (f s) s := by
    intro s hs
    rw [show f s = mmse μ s / 2 - mmse ν s / 2 by unfold f; ring]
    exact (outputEntropy_deriv hi hs.1).sub (outputEntropy_deriv hj hs.1)
  have hf : Continuous f :=
    continuous_const.mul ((Inverse.mmse_continuous hi).sub (Inverse.mmse_continuous hj))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (one_div_pos.mpr ht).le
    hc hd (hf.intervalIntegrable _ _)
  unfold f F at he
  rw [intervalIntegral.integral_const_mul,Pi.sub_apply,Pi.sub_apply,
    standard_entropy μ,standard_entropy ν,sub_self,sub_zero] at he
  rw [entropy_eq hi ht,entropy_eq hj ht,add_sub_add_right_eq_sub]
  exact he.symm

private lemma entropy_reciprocal (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) {s : ℝ} (hs : 0 < s) :
    entropy μ (1/s) = entropy ν (1/s) ↔ outputEntropy μ s = outputEntropy ν s := by
  rw [entropy_eq hi (one_div_pos.mpr hs),entropy_eq hj (one_div_pos.mpr hs),
    one_div_one_div,add_left_inj]

theorem mmse_iff_entropy (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) :
    (∀ s > 0, mmse μ s = mmse ν s) ↔ ∀ t > 0, entropy μ t = entropy ν t := by
  constructor
  · intro h t ht
    apply sub_eq_zero.mp
    rw [entropy_sub_eq_integral hi hj ht]
    have he : EqOn (fun s => mmse μ s - mmse ν s) (fun _ => (0:ℝ)) [[0,1/t]] := by
      rw [uIcc_of_le (one_div_pos.mpr ht).le]
      exact fun s hs => sub_eq_zero.mpr (Inverse.to_zero hi hj h s hs.1)
    rw [intervalIntegral.integral_congr he]
    simp
  · intro h s hs
    have he : outputEntropy μ =ᶠ[𝓝 s] outputEntropy ν :=
      (lt_mem_nhds hs).mono fun _ hv =>
        (entropy_reciprocal hi hj hv).mp (h _ (one_div_pos.mpr hv))
    have hd := (outputEntropy_deriv hi hs).unique
      ((outputEntropy_deriv hj hs).congr_of_eventuallyEq he)
    linarith

/-- If between every two points of an infinite set there is a point of T,
then intersecting T with the successive initial segments gives infinitely
many distinct subsets of T. -/
private lemma infinite_between {S T : Set ℝ} (h : S.Infinite)
    (hb : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ c ∈ T, a < c ∧ c < b) : T.Infinite := by
  let f (x : ℝ) := T ∩ Iio x
  have hm : MapsTo f S (𝒫 T) := fun _ _ => inter_subset_left
  have hi : StrictMonoOn f S := by
    intro a ha b hb' hab
    obtain ⟨c,hc,hac,hcb⟩ := hb a ha b hb' hab
    refine ⟨inter_subset_inter_right _ (Iio_subset_Iio hab.le),?_⟩
    intro hsub
    exact hac.not_ge (le_of_lt (show c < a from (hsub ⟨hc,hcb⟩).2))
  exact fun ht => h (ht.powerset.of_injOn hm hi.injOn)

/-- Rolle's theorem at reciprocal heat times transfers infinite agreement
of the entropy curves to infinite agreement of the MMSE curves. -/
theorem mmse_infinite_of_entropy (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (h : {t : ℝ | 0 < t ∧ entropy μ t = entropy ν t}.Infinite) :
    {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Infinite := by
  have hS : {s : ℝ | 0 < s ∧ outputEntropy μ s = outputEntropy ν s}.Infinite := by
    apply (h.image (f:=fun t => t⁻¹) (fun _ _ _ _ e => inv_inj.mp e)).mono
    rintro _ ⟨t,⟨ht,he⟩,rfl⟩
    refine ⟨inv_pos.mpr ht,(entropy_reciprocal hi hj (inv_pos.mpr ht)).mp ?_⟩
    simpa only [one_div,inv_inv] using he
  apply infinite_between hS
  rintro a ⟨ha,hea⟩ b ⟨_,heb⟩ hab
  let F := outputEntropy μ - outputEntropy ν
  have hc : ContinuousOn F (Icc a b) := by
    intro x hx
    have hp := ha.le.trans hx.1
    exact ((output_cont hi hp).sub (output_cont hj hp)).continuousWithinAt
  have he : F a = F b := by simp [F,hea,heb]
  obtain ⟨s,hs,hd⟩ := exists_hasDerivAt_eq_zero (f':=fun s => mmse μ s/2 - mmse ν s/2)
    hab hc he (fun _ h => (outputEntropy_deriv hi (ha.trans h.1)).sub
      (outputEntropy_deriv hj (ha.trans h.1)))
  exact ⟨s,⟨ha.trans hs.1,by linarith⟩,hs⟩

end MMSE.Heat
