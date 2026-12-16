import USetup

/-! # Local approximation of analytic functions by finite exponential sums -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real Interval
namespace MMSE.Inverse
open Complex (I)

/-- A positive quadrature rule for exponentials on the finite interval. -/
def LocalQuadrature (L : ℝ) : Prop :=
  ∃ n : ℕ, ∃ t w : Fin n → ℝ,
    (n:ℝ) ≤ Real.exp (L/2000) ∧
    (∀ i, t i ∈ Icc 0 (L/10)) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = L/10 ∧
    ∀ c : ℂ, ‖c‖ ≤ 10^7*L^2 →
      ‖(∫ v : ℝ in 0..(L/10), Complex.exp (c*v)) -
        ∑ i, (w i : ℂ)*Complex.exp (c*t i)‖ ≤ Real.exp (-10000*L)

/-- Analyticity and bounds on the rectangle and on its horizontal midline. -/
structure LocalHyp (L j : ℝ) (f : ℂ → ℂ) : Prop where
  center : |j| ≤ 61000*L^2
  analytic : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 → AnalyticAt ℂ f z
  rect : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 → ‖f z‖ ≤ Real.exp (3300*L)
  edge : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 → 199998 ≤ |z.re-j| →
    ‖f z‖ ≤ Real.exp (-4100*L)
  real : ∀ ω : ℝ, |ω-j| ≤ 200000 → ‖f ω‖ ≤ Real.exp (-(97/100)*L)

/-- Approximation on the full frequency range, extending by zero outside the rectangle. -/
def LocalApprox (L : ℝ) : Prop :=
  ∀ (j : ℝ) (f : ℂ → ℂ), LocalHyp L j f →
    ∃ n : ℕ, ∃ t : Fin n → ℝ, ∃ w : Fin n → ℂ,
      (n:ℝ) ≤ Real.exp (L/1000) ∧
      (∀ i, |t i| ≤ L/10) ∧ (∑ i, ‖w i‖) ≤ Real.exp (-(95/100)*L) ∧
      ∀ ω : ℝ, |ω| ≤ 4000000*L^2 →
        ‖(if |ω-j| ≤ 200000 then f ω else 0) -
          ∑ i, w i * Complex.exp (-I*t i*ω)‖ ≤ Real.exp (-3000*L)

end MMSE.Inverse
