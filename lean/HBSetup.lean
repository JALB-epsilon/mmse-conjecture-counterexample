import HXApprox

/-! # Integral expansion hypotheses for a finite signal constellation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Horizon

/-- Interior half of a gap measured from its midpoint toward one support point. -/
def HalfExpansion : Prop :=
  ∀ (S : Finset ℝ) (w a b : ℝ → ℝ) (d r H A L δ : ℝ),
    0 < d → 0 ≤ r → 0 < L → 0 < δ →
    (∀ i ∈ S, 0 ≤ w i) →
    (∀ i ∈ S, ∀ y ∈ Icc 0 L, δ ≤ b i + a i * y) →
    (∀ y ∈ Icc 0 L, 0 ≤ H + A*y + y^2/2) →
    Expand (fun s : ℝ => √s * ∫ y in Ioc (0:ℝ) L,
      Real.exp (-s * (H + A*y + y^2/2)) /
        (1 + r * Real.exp (-s*d*y) + ∑ i ∈ S, w i * Real.exp (-s * (b i + a i*y))))

/-- Outward half-line from an extreme support point. -/
def TailExpansion : Prop :=
  ∀ (S : Finset ℝ) (w a b : ℝ → ℝ) (H A δ : ℝ),
    0 ≤ H → 0 ≤ A → 0 < δ →
    (∀ i ∈ S, 0 ≤ w i) →
    (∀ i ∈ S, 0 ≤ a i) →
    (∀ i ∈ S, δ ≤ b i) →
    Expand (fun s : ℝ => √s * ∫ y in Ioi (0:ℝ),
      Real.exp (-s * (H + A*y + y^2/2)) /
        (1 + ∑ i ∈ S, w i * Real.exp (-s * (b i + a i*y))))

end Horizon

end MMSE
