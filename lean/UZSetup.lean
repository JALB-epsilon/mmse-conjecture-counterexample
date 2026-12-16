import UPSetup

/-! # Complex synthesis before taking real coefficients and eliminating tiny terms -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

open Complex (I)

/-- Weighted uniform approximation of the Fourier transform by finitely
many translated scores of central perturbations. -/
def ComplexBatch {m : ℕ} {d : ℝ} (p : Pattern m d) (H L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (N t : Fin n → ℝ) (w : Fin n → ℂ),
    (n:ℝ) ≤ Real.exp (L/100) ∧ (∀ i, H ≤ N i ∧ N i ≤ 500*L) ∧
    (∀ i, |t i| ≤ L/10) ∧ (∑ i, ‖w i‖) ≤ Real.exp (-(93/100)*L) ∧
    ∀ ω : ℝ, cost ω * ‖spec f ω -
      ∑ i, (w i * Complex.exp (-I*t i*ω)) * p.score (N i) ω‖ ≤ Real.exp (-2200*L)

end Inverse

end MMSE
