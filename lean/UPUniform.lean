import UPProfile

/-! # Uniform analytic and high-frequency estimates for the perturbations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern
variable {d C N L x : ℝ} {p : Pattern 1000000 d} {s : ℂ}

theorem regular_and_large (p : Pattern 1000000 d) :
    ∃ C : ℝ, ∀ᶠ N : ℝ in atTop, p.RegularAt C N ∧ Enough C d N := by
  obtain ⟨C,hc,h⟩ := p.regularAt_eventually
  exact ⟨C,h.and (enough hc p.radius)⟩

theorem analytic_score (p : Pattern 1000000 d) :
    ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ 250000 → AnalyticAt ℂ (p.score N) ζ := by
  obtain ⟨C,hC⟩ := p.regular_and_large
  filter_upwards [hC] with N hn ζ hz
  rw [score_as_trans]
  exact (raw_bound hn.1 hn.2).holomorphic (by linarith)

theorem packet_small (p : Pattern 1000000 d) :
    ∀ᶠ N : ℝ in atTop, Small (p.diff N) (Real.exp (N/50000)) := by
  obtain ⟨C,hC⟩ := p.regular_and_large
  exact hC.mono fun _ hn => raw_small hn.1 hn.2

theorem packet_tail (p : Pattern 1000000 d) :
    ∃ H : ℝ, ∀ᶠ L : ℝ in atTop, ∀ N : ℝ, H ≤ N → N ≤ 500*L →
      ∀ ω : ℝ, 4000000*L^2 ≤ |ω| → cost ω * ‖p.score N ω‖ ≤ Real.exp (-4000*L) := by
  obtain ⟨C,hC⟩ := p.regular_and_large
  obtain ⟨H,hH⟩ := eventually_atTop.1 hC
  refine ⟨H,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL N hn ht
  exact raw_tail (hH N hn).1 (hH N hn).2 hL ht

end Pattern

end Inverse

end MMSE
