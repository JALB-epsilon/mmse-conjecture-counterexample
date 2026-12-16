import MMinimum

/-! # Continuity of the Gaussian MMSE for a finite second moment -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma kernel_continuous {f : ℝ → ℝ} (hf : Integrable f μ) (y : ℝ) :
    Continuous (fun s => ∫ x, K s x y * f x ∂μ) := by
  apply continuous_of_dominated (bound:=fun x => (√(2*π))⁻¹ * ‖f x‖)
    (fun s => (kernel_product hf s y).aestronglyMeasurable)
  · intro s
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (K_pos _ _ _)]
    exact mul_le_mul_of_nonneg_right (K_le _ _ _) (norm_nonneg _)
  · exact hf.norm.const_mul _
  · filter_upwards with x
    simp only [K_eq]
    fun_prop

lemma risk_continuous (hi : Integrable (fun x : ℝ => x^2) μ) (y : ℝ) :
    Continuous (fun s => risk μ s y) := by
  have h0 : Continuous (fun s => ∫ x, K s x y ∂μ) := by
    simpa only [mul_one] using kernel_continuous (integrable_const (μ:=μ) (1:ℝ)) y
  have ha : Continuous (fun s => average μ s y) :=
    (kernel_continuous ((second hi).integrable (by norm_num)) y).div h0
      (fun s => (kernel_sum μ s y).2.ne')
  have h (s : ℝ) : risk μ s y = (∫ x, K s x y * x^2 ∂μ) -
      (∫ x, K s x y ∂μ) * (average μ s y)^2 := by
    simpa only [MMSE.cost,sub_zero] using
      (eq_sub_of_add_eq (complete_square hi s y 0).symm)
  simp_rw [h]
  exact (kernel_continuous hi y).sub (h0.mul (ha.pow 2))

lemma total_cost (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    Integrable (fun y => ∫ x, K s x y*x^2 ∂μ) ∧
    (∫ y, ∫ x, K s x y*x^2 ∂μ) = ∫ x, x^2 ∂μ := by
  let F : ℝ × ℝ → ℝ := fun z => z.1^2
  have hf : Measurable F := by unfold F; fun_prop
  have hj : Integrable (noisy s F) (μ.prod noise) := hi.comp_fst _
  refine ⟨((weighting_iff hf s).mp hj).integral_prod_right,(weighting hf hj).symm.trans ?_⟩
  change (∫ z : ℝ × ℝ, z.1^2 ∂μ.prod noise) = _
  rw [integral_fun_fst (fun x : ℝ => x^2)]
  simp

lemma lower_clip {F : ℝ → ℝ → ℝ} (hi : ∀ s, Integrable (F s))
    (hn : ∀ s y, 0 ≤ F s y) (hc : ∀ y, Continuous (fun s => F s y)) (a : ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ s, g s ≤ ∫ y, F s y) ∧ g a = ∫ y, F a y := by
  refine ⟨fun s => ∫ y, min (F s y) (F a y),?_,fun s =>
    integral_mono ((hi s).inf (hi a)) (hi s) (fun y => min_le_left _ _),by simp⟩
  apply continuous_of_dominated (bound:=F a)
    (fun s => ((hi s).inf (hi a)).aestronglyMeasurable) _ (hi a)
  · filter_upwards with y
    exact (hc y).min continuous_const
  · intro s
    filter_upwards with y
    change ‖min (F s y) (F a y)‖ ≤ F a y
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn s y) (hn a y))]
    exact min_le_right _ _

lemma mmse_continuous (hi : Integrable (fun x : ℝ => x^2) μ) : Continuous (mmse μ) := by
  rw [continuous_iff_continuousAt]
  intro a
  let G : ℝ → ℝ → ℝ := fun s y => (∫ x, K s x y*x^2 ∂μ) - risk μ s y
  have gi (s : ℝ) : Integrable (G s) := (total_cost hi s).1.sub (risk_int hi s)
  have gn (s y : ℝ) : 0 ≤ G s y := sub_nonneg.mpr
    (by simpa only [MMSE.cost,sub_zero] using minimum hi s y 0)
  have gc (y : ℝ) : Continuous (fun s => G s y) :=
    (kernel_continuous hi y).sub (risk_continuous hi y)
  have ge (s : ℝ) : (∫ y, G s y) = (∫ x, x^2 ∂μ) - mmse μ s := by
    unfold G
    rw [integral_sub (total_cost hi s).1 (risk_int hi s),(total_cost hi s).2]
    rfl
  obtain ⟨g,gm,gle,ga⟩ := lower_clip gi gn gc a
  obtain ⟨f,fm,fle,fa⟩ := lower_clip (risk_int hi) (risk_nonneg μ) (risk_continuous hi) a
  have hu : Continuous (fun s => (∫ x, x^2 ∂μ) - g s) := continuous_const.sub gm
  have h₁ := fm.tendsto a
  have h₂ := hu.tendsto a
  rw [fa] at h₁
  simp only [ga,ge,sub_sub_cancel] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ fle fun s =>
    le_sub_comm.mp (le_trans (gle s) (ge s).le)

lemma to_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (he : ∀ s > 0, mmse μ s = mmse ν s) :
    ∀ s ≥ 0, mmse μ s = mmse ν s := by
  intro s hs
  have ht : s ∈ closure (Ioi (0:ℝ)) := by rw [closure_Ioi]; exact hs
  exact (closure_minimal (fun u hu => he u hu)
    (isClosed_eq (mmse_continuous hi) (mmse_continuous hj))) ht

end Inverse

end MMSE
