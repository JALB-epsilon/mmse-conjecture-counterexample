import MLocal

/-! # Exact integrated edge bounds on countably many sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def pairMM (s : ℝ) (e : Edge μ d) := ∫ y, pair s y e

omit [IsProbabilityMeasure μ] in
lemma pair_meas (s : ℝ) (e : Edge μ d) : Measurable (fun y => pair s y e) := by
  unfold pair loss jointLoss W K gaussianPDFReal
  fun_prop

lemma short_nonneg (μ : Measure ℝ) (d s y : ℝ) : 0 ≤ shortRisk μ d s y :=
  tsum_nonneg (fun _ => loss_nonneg _ _ _ _ _)

lemma tight_integral {F G : ℝ → ℝ} (hf : Integrable F) (hg : Integrable G)
    (h : ∀ y, F y ≤ G y) (he : (∫ y, G y) ≤ ∫ y, F y) : ∃ y, G y ≤ F y := by
  have ha : (∫ y, G y-F y) = 0 := by
    rw [integral_sub hg hf,sub_eq_zero]
    exact le_antisymm he (integral_mono hf hg h)
  have h0 : 0 ≤ fun y => G y-F y := fun y => sub_nonneg.mpr (h y)
  obtain ⟨y,hy⟩ := ((integral_eq_zero_iff_of_nonneg h0 (hg.sub hf)).mp ha).exists
  exact ⟨y,sub_nonpos.mp (le_of_eq hy)⟩

open Edge
namespace Spaced
variable (H : Spaced μ d) (hd : 0 < d) (hi : Integrable (fun x : ℝ => x^2) μ)
include H hd hi

lemma short_int (s : ℝ) : Integrable (shortRisk μ d s) := by
  haveI := H.edges hd
  have hm : Measurable (shortRisk μ d s) := by
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Edge μ d)))
      (f:=fun S y => ∑ e ∈ S, pair s y e)
    · exact fun S => Finset.measurable_sum _ (fun e _ => pair_meas s e)
    exact tendsto_pi_nhds.mpr (fun y => (H.pair_sum hd hi s y).hasSum)
  exact (risk_int hi s).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (short_nonneg _ _ _ _)]
      exact H.lower hd hi s y)

lemma terms (s : ℝ) : HasSum (pairMM s : Edge μ d → ℝ) (shortMM μ d s) := by
  haveI := H.edges hd
  refine hasSum_integral_of_dominated_convergence (F:=fun e y => pair s y e)
    (fun e y => pair s y e) (fun e => (pair_meas s e).aestronglyMeasurable) ?_
    (ae_of_all _ fun y => H.pair_sum hd hi s y) (H.short_int hd hi s)
    (ae_of_all _ fun y => (H.pair_sum hd hi s y).hasSum)
  intro e
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ pair s y e from loss_nonneg _ _ _ _ _)]

lemma residual_nonneg (s : ℝ) : shortMM μ d s ≤ mmse μ s :=
  integral_mono (H.short_int hd hi s) (risk_int hi s) (H.lower hd hi s)

lemma residual (hs : 1 ≤ s) :
    mmse μ s ≤ shortMM μ d s + tailMass (2*d)*Real.exp (-s*((2*d)^2/8)) := by
  obtain ⟨hg,he⟩ := guard_integral μ (2*d) s
  rw [mmse,shortMM,←he,integral_prod_symm _ hg,←integral_add (H.short_int hd hi s)
    hg.integral_prod_right]
  apply integral_mono_ae (risk_int hi s) ((H.short_int hd hi s).add hg.integral_prod_right)
  filter_upwards [hg.prod_left_ae] with y hy using H.upper_window hd hi hs hy

lemma short_exact (e : Edge μ d) (he : mmse μ s ≤ shortMM μ d s) :
    μ.support = {L e,R e} := by
  obtain ⟨y,hy⟩ := tight_integral (H.short_int hd hi s) (risk_int hi s) (H.lower hd hi s) he
  exact H.saturation hd hi e hy
end Spaced


end MMSE
