import NDDecoder

/-! # The high signal upper bound for a law with designated atoms -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R s : ℝ}

/-- Compare the scaled MMSE to the mean squared loss of any noise predictor. -/
lemma noise_predictor (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 < s)
    {h : ℝ → ℝ} (hm : Measurable h)
    (hj : Integrable (fun p : ℝ × ℝ => (p.2-h (√s*p.1+p.2))^2) (μ.prod noise)) :
    s * mmse μ s ≤ ∫ p : ℝ × ℝ, (p.2-h (√s*p.1+p.2))^2 ∂μ.prod noise := by
  let v (y : ℝ) := (y-h y)/√s
  let F (p : ℝ × ℝ) := s * (p.1 - v p.2)^2
  have hf : Measurable F := by unfold F v; fun_prop
  have he : (fun p : ℝ × ℝ => F (p.1,obs Prod.fst Prod.snd s p)) =
      fun p : ℝ × ℝ => (p.2-h (√s*p.1+p.2))^2 := by
    funext p
    change s * (p.1 - v (√s*p.1+p.2))^2 = _
    have hv : √s * (p.1 - v (√s*p.1+p.2)) = -(p.2-h (√s*p.1+p.2)) := by
      unfold v
      rw [mul_sub,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hs).ne']
      ring
    exact (congrArg (· * (p.1 - v (√s*p.1+p.2))^2) (Real.sq_sqrt hs.le).symm).trans
      (by rw [← mul_pow,hv,neg_sq])
  rw [← he] at hj ⊢
  obtain ⟨hint,heq⟩ := (canonical hi).transform s hf hj
  rw [heq,mmse,← integral_const_mul]
  refine integral_mono ((risk_int hi s).const_mul s) hint fun y => ?_
  calc
    _ ≤ s*cost μ s y (v y) := mul_le_mul_of_nonneg_left (minimum hi s y _) hs.le
    _ = _ := by
      rw [cost,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

namespace Decoder

variable (μ) (S : Finset ℝ)

lemma noise_int : Integrable (fun p : ℝ × ℝ => p.2^2) (μ.prod noise) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq.comp_snd μ

lemma majorant_int (R : ℝ) :
    Integrable (fun p : ℝ × ℝ => 2*p.2^2 + 2*(S.card*R)^2) (μ.prod noise) :=
  ((noise_int μ).const_mul _).add (integrable_const _)

lemma loss_int (hR : 0 ≤ R) (s : ℝ) : Integrable (loss S R s) (μ.prod noise) :=
  (majorant_int μ S R).mono' (loss_meas S R s).aestronglyMeasurable
    (ae_of_all _ (loss_bound S s hR))

lemma inner_limit (hR : 0 ≤ R) :
    Tendsto (fun s => ∫ p, loss S R s p ∂μ.prod noise) atTop
      (𝓝 (∫ p, clipped S R p ∂μ.prod noise)) :=
  tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun s => (loss_meas S R s).aestronglyMeasurable)
    (.of_forall fun s => ae_of_all _ (loss_bound S s hR))
    (majorant_int μ S R) (ae_of_all _ (loss_limit S R))

lemma finalLoss_integral : (∫ p, finalLoss S p ∂μ.prod noise) = μ.real (S : Set ℝ)ᶜ := by
  have hf := (noise_int μ).mono' (finalLoss_meas S).aestronglyMeasurable
    (ae_of_all _ (finalLoss_bound S))
  have he : (fun x => ∫ z, finalLoss S (x,z) ∂noise) =
      ((S : Set ℝ)ᶜ).indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ S
    · simp [finalLoss,hx]
    · simp [finalLoss,hx,noise,Heat.Conditioning.second_gaussian]
  rw [integral_prod _ hf,he,integral_indicator S.measurableSet.compl,setIntegral_const,
    smul_eq_mul,mul_one]

lemma outer_limit :
    Tendsto (fun R => ∫ p, clipped S R p ∂μ.prod noise) atTop (𝓝 (μ.real (S : Set ℝ)ᶜ)) := by
  rw [← finalLoss_integral]
  exact tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun R => (clipped_meas S R).aestronglyMeasurable)
    (.of_forall fun R => ae_of_all _ (clipped_bound S R))
    (noise_int μ) (ae_of_all _ (clipped_limit S))

end Decoder

open Decoder

/-- Each designated atom contributes zero to the upper limit of the scaled
error. The assertion holds for every finite set of sites and any input law
of finite second moment. -/
theorem dimension_upper (hi : Integrable (fun x : ℝ => x^2) μ) (S : Finset ℝ)
    {r : ℝ} (hr : μ.real (S : Set ℝ)ᶜ < r) :
    ∀ᶠ s : ℝ in atTop, s * mmse μ s < r := by
  obtain ⟨R,hR,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((outer_limit μ S).eventually_lt_const hr)).exists
  filter_upwards [eventually_gt_atTop (0:ℝ),(inner_limit μ S hR).eventually_lt_const h]
    with s hs hu
  exact (noise_predictor hi hs (predict_meas S R s) (loss_int μ S hR s)).trans_lt hu

end MMSE.SamplingLaw
