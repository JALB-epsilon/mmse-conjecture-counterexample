import MWaveDelta

/-! # Asymptotic discrepancy for countable separated laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b c d δ s t r x y z h T C : ℝ} {m n k j : ℕ} {f g : ℝ → ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


lemma tiny (h : ∀ᶠ s : ℝ in atTop, |f s| ≤ C*Real.exp (-s*T)) (ha : rate a < T)
    (j : ℕ) : Tendsto (fun s => resolutionFactor j a s*f s) atTop (𝓝 0) := by
  have ht := (resolutionFactor_small j ha).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [h,eventually_gt_atTop 0] with s hb hs
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (resolutionFactor_pos j a hs),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hb (resolutionFactor_pos j a hs).le

lemma Spaced.rest_small (H : Spaced μ δ) (hδ : 0 < δ)
    (hi : Integrable (fun x : ℝ => x^2) μ) (ha : 0 < a) (hu : a < 2*δ) (j : ℕ) :
    Tendsto (fun s => resolutionFactor j a s*(mmse μ s-(H.mix hδ).value s)) atTop (𝓝 0) := by
  apply tiny (C:=tailMass (2*δ)) _ (rate_increasing ha hu)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  rw [H.mix_value hδ hi (by linarith),abs_of_nonneg (sub_nonneg.mpr (H.residual_nonneg hδ hi s))]
  exact sub_le_iff_le_add'.mpr (H.residual hδ hi hs)

lemma sign_of_leading (ha : c ≠ 0)
    (he : Tendsto (fun s => resolutionFactor j a s*(f s-g s)) atTop (𝓝 c)) :
    (∀ᶠ s in atTop, f s < g s) ∨ (∀ᶠ s in atTop, g s < f s) := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · left
    filter_upwards [he.eventually (gt_mem_nhds hn),eventually_gt_atTop (0:ℝ)] with s hs hs'
    exact sub_neg.mp (neg_of_mul_neg_right hs (resolutionFactor_pos j a hs').le)
  right
  filter_upwards [he.eventually (lt_mem_nhds hp),eventually_gt_atTop (0:ℝ)] with s hs hs'
  exact sub_pos.mp (pos_of_mul_pos_right hs (resolutionFactor_pos j a hs').le)

theorem gap_leading (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ δ) (J : Spaced ν δ) (hδ : 0 < δ) (hd : 0 < d) (hu : d < 2*δ)
    (hm : SingleLength μ d δ) (hn : SingleLength ν d δ)
    (he : ∀ i < j, (H.mix hδ).evenMoment i = (J.mix hδ).evenMoment i) :
    Tendsto (fun s => resolutionFactor j d s*(mmse μ s-mmse ν s)) atTop
      (𝓝 (multiplier j d*((H.mix hδ).evenMoment j-(J.mix hδ).evenMoment j))) := by
  haveI := H.edges hδ
  haveI := J.edges hδ
  have ht := Mixture.first_asymptotic (H.strip hδ) (J.strip hδ) hm hn he
  have hz := (ht.add (H.rest_small hδ hi hd hu j)).sub (J.rest_small hδ hj hd hu j)
  rw [add_zero,sub_zero] at hz
  refine hz.congr' (Eventually.of_forall fun s => ?_)
  ring

theorem gap_order (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ δ) (J : Spaced ν δ) (hδ : 0 < δ) (hd : 0 < d) (hu : d < 2*δ)
    (hm : SingleLength μ d δ) (hn : SingleLength ν d δ)
    (he : (H.mix hδ).labels ≠ (J.mix hδ).labels) :
    (∀ᶠ s in atTop, mmse μ s < mmse ν s) ∨ (∀ᶠ s in atTop, mmse ν s < mmse μ s) := by
  obtain ⟨j,hj1,hj2⟩ := Mixture.first (H.strip hδ) (J.strip hδ) he
  exact sign_of_leading (mul_ne_zero (multiplier_ne hd j) (sub_ne_zero.mpr hj2))
    (gap_leading hi hj H J hδ hd hu hm hn hj1)


end MMSE
