import UYFit
import UTGaussian
import UJSetup

/-! # Frequency band assumptions for complex synthesis -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Spectral

open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
variable {G a χ : ℂ → ℂ}

structure Band (p : Pattern m d) (H L : ℝ) : Prop where
  large : 1000000 ≤ L
  localApprox : LocalApprox L
  score : ∀ N : ℝ, H ≤ N → N ≤ 500*L → ∀ ω : ℝ,
    cost ω * ‖p.score N ω‖ ≤ Real.exp (L/100)
  far : ∀ N : ℝ, H ≤ N → N ≤ 500*L → ∀ ω : ℝ, 4000000*L^2 ≤ |ω| →
    cost ω * ‖p.score N ω‖ ≤ Real.exp (-4000*L)

structure Target (L : ℝ) (G : ℂ → ℂ) : Prop where
  strip : ∀ ζ : ℂ, |ζ.im| ≤ 100000 → AnalyticAt ℂ G ζ ∧ ‖G ζ‖ ≤ Real.exp (100*L)
  real : ∀ ω : ℝ, cost ω * ‖G ω‖ ≤ Real.exp (-L)
  far : ∀ ω : ℝ, 30000*L^2 ≤ |ω| → cost ω * ‖G ω‖ ≤ Real.exp (-4000*L)

lemma Band.pos (h : Band p H L) : 0 < L := by linarith [h.large]

def localized (χ G a : ℂ → ℂ) (z : ℂ) : ℂ := χ z * G z * a z

def part (p : Pattern m d) (L j N : ℝ) (f : ℂ → ℂ) (ω : ℝ) :=
  if |ω| ≤ 4000000*L^2 ∧ |ω-j| ≤ 200000 then f ω * p.score N ω else 0

end Spectral

end Inverse

end MMSE
