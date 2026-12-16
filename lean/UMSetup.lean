import USetup

/-! # High-signal Mellin tail for the central three-site model -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.Mellin

open Complex (I)

/-- The three-site kernel after removal of the factor q / √(2π). -/
def logistic (N : ℝ) (s : ℂ) : ℂ :=
  s ^ (1/2 : ℂ) * ∫ z : ℝ, Complex.exp (-(z:ℂ)^2 / (2*s)) * (Real.tanh z : ℂ)^2 /
    (1 + Complex.exp (s/2 - ((N + Real.log (Real.cosh z) : ℝ) : ℂ)))

/-- The Mellin contour ascends vertically at real part 3N/2 and continues along the real axis. -/
def tail (N : ℝ) (ζ : ℂ) (F : ℂ → ℂ) : ℂ :=
  (∫ t in (-(5*π))..0, I * ((((3*N/2 : ℝ):ℂ) + t*I)^(-1-I*ζ) *
    F (((3*N/2 : ℝ):ℂ) + t*I))) +
    ∫ t in Ioi (3*N/2), (t:ℂ)^(-1-I*ζ) * F t

end MMSE.Inverse.Mellin
