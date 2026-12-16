import MLabels
import MHeatSum
import MBoundaryB

/-! # The first isolated distance at arbitrary SNR samples -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b d δ s t r x y z h T C : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Edge

/-- No distances strictly between the first possible gap and the cutoff. -/
def SingleLength (μ : Measure ℝ) (d δ : ℝ) := ∀ e : Edge μ δ, gap e = d

lemma closeExp.separated (he : closeExp (mmse μ) (mmse ν) T)
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ d) (hd : 0 < d) (ht : rate d ≤ T) : Spaced ν d := by
  obtain ⟨C,hC,hb⟩ := he
  apply spaced_of_bound (c:=tailMass d+C) hj
  apply (hb.and_eventually (eventually_ge_atTop 1)).mono
  rintro s ⟨hs,h1⟩
  have hl := (abs_le.mp (hs.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith))) hC))).1
  unfold rate at hl
  linarith [H.upper hi hd h1]

lemma closeExp.at_pairs (he : closeExp (mmse μ) (mmse ν) T)
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ δ) (J : Spaced ν δ) (hδ : 0 < δ) :
    closeExp (H.mix hδ).value (J.mix hδ).value (min T (rate (2*δ))) := by
  obtain ⟨C,hC,hb⟩ := he
  refine ⟨C+|tailMass (2*δ)|,by positivity,?_⟩
  apply (hb.and_eventually (eventually_ge_atTop 1)).mono
  rintro s ⟨hs,h1⟩
  let t := min T (rate (2*δ))
  have hh := (hs.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_left T (rate (2*δ)))
    (show -s ≤ 0 by linarith))) hC))
  have hu : tailMass (2*δ)*Real.exp (-s*rate (2*δ)) ≤ |tailMass (2*δ)| * Real.exp (-s*t) :=
    mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (min_le_right _ _) (by linarith))) (Real.exp_pos _).le (abs_nonneg _)
  have h0 : 0 < s := by linarith
  rw [H.mix_value hδ hi h0,J.mix_value hδ hj h0,add_mul,abs_le]
  rw [abs_le] at hh
  dsimp only [t,rate] at *
  constructor <;> linarith [H.residual_nonneg hδ hi s,J.residual_nonneg hδ hj s,
    H.residual hδ hi h1,J.residual hδ hj h1]

lemma closeExp.osc (he : closeExp (mmse μ) (mmse ν) T)
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ δ) (J : Spaced ν δ) (hδ : 0 < δ) (hd : 0 < d)
    (hu : d < 2*δ) (hm : SingleLength μ d δ) (hn : SingleLength ν d δ) (ht : rate d < T) :
    (H.mix hδ).oscillation = (J.mix hδ).oscillation := by
  haveI := H.edges hδ
  haveI := J.edges hδ
  exact Mixture.oscillation_eq (H.strip hδ) (J.strip hδ) hm hn hd
    (he.at_pairs hi hj H J hδ) (lt_min ht (rate_increasing hd hu))

lemma closeExp.ratio (he : closeExp (mmse μ) (mmse ν) T)
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ δ) (J : Spaced ν δ) (hδ : 0 < δ) (hd : 0 < d)
    (hu : d < 2*δ) (hm : SingleLength μ d δ) (hn : SingleLength ν d δ) (ht : rate d < T)
    (e : Edge μ δ) : ∃ f : Edge ν δ, |Edge.ratio f| = |Edge.ratio e| :=
  Mixture.match_ratio (he.osc hi hj H J hδ hd hu hm hn ht) e


end MMSE
