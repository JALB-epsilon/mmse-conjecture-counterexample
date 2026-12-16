import MIsolated

/-! # Exponential comparisons for isolated first distances -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b d δ s t r x y z h T C : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Edge

lemma Mixture.labels_iff {P : Mixture ι} {Q : Mixture κ} :
    P.labels = Q.labels ↔ P.oscillation = Q.oscillation := by
  refine ⟨fun h => ?_,labels_eq⟩
  funext t
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [←P.labels_transform,←Q.labels_transform,h]

lemma same_short (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ δ) (J : Spaced ν δ) (hδ : 0 < δ)
    (hm : SingleLength μ d δ) (hn : SingleLength ν d δ)
    (he : (H.mix hδ).labels = (J.mix hδ).labels) (hs : 0 < s) :
    shortMM μ δ s = shortMM ν δ s := by
  haveI := H.edges hδ
  haveI := J.edges hδ
  rw [←H.mix_value hδ hi hs,←J.mix_value hδ hj hs,
    (H.mix hδ).value_at hm hs,(J.mix hδ).value_at hn hs]
  have hf : (H.mix hδ).soundAt d = (J.mix hδ).soundAt d := by
    funext t
    rw [Mixture.soundAt,Mixture.soundAt,Mixture.labels_iff.mp he]
  rw [hf]

lemma risk_second (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    mmse μ s ≤ ∫ x, x^2 ∂μ := by
  have hi' := hi.comp_fst noise
  obtain ⟨hj,he⟩ := (canonical hi).transform s (F:=fun z => z.1^2) (by fun_prop) hi'
  have hh : (∫ z : ℝ × ℝ, z.1^2 ∂μ.prod noise) = ∫ x, x^2 ∂μ := by
    rw [integral_prod _ hi']
    simp
  rw [←hh,he]
  exact integral_mono (risk_int hi _) hj (fun y => by simpa [cost] using minimum hi s y 0)

lemma allExp.of_tail (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) (ht : 0 ≤ T)
    (he : ∀ s ≥ 1, |mmse μ s-mmse ν s| ≤ C*Real.exp (-s*T)) :
    allExp (mmse μ) (mmse ν) T := by
  let a := (∫ x, x^2 ∂μ)+(∫ y, y^2 ∂ν)
  have ha : 0 ≤ a := by unfold a;positivity
  refine ⟨max (a*Real.exp T) C,le_max_of_le_left (by positivity),fun s hs => ?_⟩
  rcases le_total 1 s with hu|hu
  · exact (he s hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  rw [mul_assoc,←Real.exp_add]
  have hx : 1 ≤ Real.exp (T+-s*T) := Real.one_le_exp_iff.mpr (by nlinarith)
  apply le_trans _ (le_mul_of_one_le_right ha hx)
  rw [abs_le]
  unfold a
  constructor <;> linarith [risk_second hi s,risk_second hj s,mmse_nonneg μ s,mmse_nonneg ν s]

lemma labels_all (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ δ) (J : Spaced ν δ) (hδ : 0 < δ)
    (hm : SingleLength μ d δ) (hn : SingleLength ν d δ)
    (he : (H.mix hδ).labels = (J.mix hδ).labels) :
    allExp (mmse μ) (mmse ν) (rate (2*δ)) := by
  apply allExp.of_tail (C:=tailMass (2*δ)) hi hj (by unfold rate; positivity)
  intro s hs
  have hu := same_short hi hj H J hδ hm hn he (show 0 < s by linarith)
  rw [abs_le,rate]
  constructor <;> linarith [H.residual_nonneg hδ hi s,J.residual_nonneg hδ hj s,
    H.residual hδ hi hs,J.residual hδ hj hs]

lemma allExp.mono {f g : ℝ → ℝ} (h : allExp f g T) (ht : t ≤ T) : allExp f g t := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun s hs => (h s hs).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hs))) hC)⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma allExp.precise (h : allExp (mmse μ) (mmse ν) T) : precise μ ν 0 1 T := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,Eventually.of_forall fun n => h _ (by positivity)⟩

lemma gap_all (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ d) (J : Spaced ν d) (hd : 0 < d) :
    allExp (mmse μ) (mmse ν) (rate d) := by
  apply allExp.of_tail (C:=tailMass d) hi hj (by unfold rate;positivity)
  intro s hs
  rw [abs_le,rate]
  constructor <;> linarith [H.upper hi hd hs,J.upper hj hd hs,mmse_nonneg μ s,mmse_nonneg ν s]

theorem different_labels (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ d) (J : Spaced ν d) (hd : 0 < d) (hδ : 0 < δ)
    (hl : δ ≤ d) (hu : d < 2*δ) (hm : SingleLength μ d δ) (hn : SingleLength ν d δ)
    (he : ((H.weaken hl).mix hδ).labels ≠ ((J.weaken hl).mix hδ).labels) :
    (∀ᶠ s : ℝ in atTop, mmse μ s ≠ mmse ν s) ∧
    Tendsto (fun s : ℝ => -Real.log |mmse μ s-mmse ν s|/s) atTop (𝓝 (rate d)) := by
  have h := gap_all hi hj H J hd
  refine threshold_limit (by unfold rate;positivity) (fun t _ => ⟨fun hh => ?_,
    fun ht => (h.mono ht).often⟩) h
  by_contra! ht
  exact he (Mixture.labels_eq (hh.osc hi hj _ _ hδ hd hu hm hn ht))


end MMSE
