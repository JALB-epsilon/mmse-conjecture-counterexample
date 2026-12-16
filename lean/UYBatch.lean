import UYSum

/-! # Complex synthesis from the analytic and quadrature estimates -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

open Spectral

/-- Combining local inverses and exponential approximation gives a finite batch
with complex coefficients for each sufficiently large scale. -/
theorem complex_batch {d : ℝ} (p : Pattern 1000000 d)
    (hloc : ∀ᶠ L : ℝ in atTop, LocalApprox L)
    (ha : ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ 250000 → AnalyticAt ℂ (p.score N) ζ)
    (hs : ∀ᶠ N : ℝ in atTop, Small (p.diff N) (Real.exp (N/50000)))
    (hg : ∀ᶠ L : ℝ in atTop, ∀ P Q : Cloud, Prepared 1000000 L P Q →
      ∃ G : ℂ → ℂ, (∀ ω : ℝ, G ω = spec (P.profile-Q.profile) ω) ∧
        (∀ ζ : ℂ, |ζ.im| ≤ 100000 → AnalyticAt ℂ G ζ ∧ ‖G ζ‖ ≤ Real.exp (100*L)) ∧
        (∀ ω : ℝ, 30000*L^2 ≤ |ω| → cost ω * ‖G ω‖ ≤ Real.exp (-4000*L)))
    (ht : ∃ H : ℝ, ∀ᶠ L : ℝ in atTop, ∀ N : ℝ, H ≤ N → N ≤ 500*L →
      ∀ ω : ℝ, 4000000*L^2 ≤ |ω| → cost ω * ‖p.score N ω‖ ≤ Real.exp (-4000*L))
    (H : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : Cloud, Prepared 1000000 L P Q →
      Small (P.profile-Q.profile) (Real.exp (-L)) →
      ComplexBatch p H L (P.profile-Q.profile) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 hs
  obtain ⟨B,hB⟩ := ht
  let R := max H (max A B)
  have hH : H ≤ R := le_max_left _ _
  have hR : max A B ≤ R := le_max_right _ _

  filter_upwards [hloc,hg,hB,gaussian_partition,eventually_ge_atTop (1000000:ℝ),
    p.local_inverse (by norm_num) ha R] with L h₀ h₁ h₂ hw hL hi
  intro P Q hp hsmall
  obtain ⟨G,hG,hstrip,hfar⟩ := h₁ P Q hp
  have hb : Band p R L := by
    refine ⟨hL,h₀,?_,fun N hn => h₂ N ((le_max_right A B).trans (hR.trans hn))⟩
    intro N hn hcap ω
    have hN := hA N ((le_max_left A B).trans (hR.trans hn))
    exact (hN.bound ω).trans (Real.exp_le_exp.mpr (by linarith))
  have htarget : Target L G := by
    refine ⟨hstrip,fun ω => ?_,hfar⟩
    rw [hG]
    exact hsmall.bound ω
  exact assemble hb htarget hG hH hi hw

end Pattern

end Inverse

end MMSE
