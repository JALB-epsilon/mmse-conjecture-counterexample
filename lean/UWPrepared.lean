import UWEnvelope
import UWDecay

/-! # The input residual for the synthesis step -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse

/-- The residual spectrum extends analytically across the full working strip.
Its weighted tail beyond the central frequency window is exponentially small. -/
theorem prepared_bound :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : Cloud, Prepared 1000000 L P Q →
      ∃ G : ℂ → ℂ, (∀ ω : ℝ, G ω = spec (P.profile-Q.profile) ω) ∧
        (∀ ζ : ℂ, |ζ.im| ≤ 100000 → AnalyticAt ℂ G ζ ∧ ‖G ζ‖ ≤ Real.exp (100*L)) ∧
        (∀ ω : ℝ, 30000*L^2 ≤ |ω| → cost ω * ‖G ω‖ ≤ Real.exp (-4000*L)) := by
  have ht : Tendsto (fun L : ℝ => 5*L) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [Prepared.envelope,eventually_ge_atTop (1:ℝ),
    ht.eventually (width_eventually (1/5) (by norm_num))] with L he hL hw P Q h
  have hb : 2*Real.exp (99*L) ≤ Real.exp (100*L) := by
    have h₂ : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    rw [show 100*L = L + 99*L by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _)
  have H := he P Q h
  refine ⟨trans (Prepared.residual P Q),Prepared.residual_spec P Q,?_,?_⟩
  · intro ζ hz
    have hz' : |ζ.im| < 100001 := by linarith
    refine ⟨H.holomorphic hz', (H.decay hz'.le).trans ?_⟩
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (width_pos H.large).le)
        (abs_nonneg _)))).trans hb
  · intro ω hω
    have hw' : π / width (5*L) ≤ 6*L := by rw [pi_div_width]; linarith
    refine (H.far_decay (by linarith) (by norm_num : (0:ℝ) < 6)
      (by norm_num : (0:ℝ) ≤ 30000) (by norm_num) hb hw' hω).trans ?_
    rw [Real.exp_le_exp]
    linarith

end MMSE.Inverse
