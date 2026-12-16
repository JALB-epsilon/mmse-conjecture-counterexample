import ZSetup

/-! # Finite posterior moments in Gaussian coordinates -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {s : ℝ}

private def posteriorWeight (A : Model) (s t x : ℝ) :=
  A.p x * Real.exp (x*t-s*x^2/2)

private lemma posterior_pos (A : Model) (s t : ℝ) (x : ℝ) (hx : x ∈ A.S) :
    0 < posteriorWeight A s t x := mul_pos (A.mass_pos x hx) (Real.exp_pos _)

private lemma moment_real (A : Model) (k : ℕ) (s t : ℝ) :
    A.moment k s t = ↑(∑ x ∈ A.S, posteriorWeight A s t x * x^k) := by
  simp [Model.moment, Model.tilt,posteriorWeight,Complex.ofReal_exp]

private lemma cost_real (A : Model) (s t : ℝ) :
    A.cost s t = ↑(energy A.S (posteriorWeight A s t)) := by
  let w := posteriorWeight A s t
  have hp : 0 < ∑ x ∈ A.S, w x :=
    Finset.sum_pos (posterior_pos A s t) ⟨A.R,A.right⟩
  have he : energy A.S w =
      (∑ x ∈ A.S, w x * x^2) - (∑ x ∈ A.S, w x * x)^2 / (∑ x ∈ A.S, w x) := by
    rw [energy,at_formula,center]
    field_simp
    ring
  rw [Model.cost,moment_real,moment_real,moment_real,he]
  simp [w]

private lemma kernel_scaled (hs : 0 ≤ s) (x y : ℝ) :
    K s x y = density y * Real.exp (x*(√s*y)-s*x^2/2) := by
  rw [K_eq,density,mul_assoc,← Real.exp_add]
  congr 2
  linear_combination -x^2/2 * Real.sq_sqrt hs

private lemma risk_scaled (A : Model) (hs : 0 ≤ s) (y : ℝ) :
    blockRisk A.S A.p s y = density y * energy A.S (posteriorWeight A s (√s*y)) := by
  apply energy_scale (posterior_pos A s (√s*y)) (density_pos y)
  intro x _
  rw [scores,posteriorWeight,kernel_scaled hs]
  ring

private lemma gauss_scaled (hs : 0 < s) (y : ℝ) :
    gauss s ↑(√s*y) = ↑(Real.exp (-y^2/2)) := by
  have h : -((√s*y)^2)/(2*s) = -y^2/2 := by
    rw [mul_pow,Real.sq_sqrt hs.le]
    field_simp
  rw [←h,gauss,Complex.ofReal_exp]
  push_cast
  rfl

lemma cost_scaled (A : Model) (hs : 0 < s) (y : ℝ) :
    gauss s ↑(√s*y) * A.cost s ↑(√s*y) = ↑(√(2*π)*blockRisk A.S A.p s y) := by
  rw [gauss_scaled hs,cost_real,←Complex.ofReal_mul,risk_scaled A hs.le,density]
  congr 1
  have h : 0 < √(2*π) := by positivity
  field_simp

lemma sym_scaled (A : Model) (hs : 0 < s) (y : ℝ) :
    gauss s ↑(√s*y) * A.sym s ↑(√s*y) =
      ↑(√(2*π)*(blockRisk A.S A.p s y + blockRisk A.S A.p s (-y))) := by
  have h := cost_scaled A hs (-y)
  rw [mul_neg,Complex.ofReal_neg,gauss,neg_sq,←gauss] at h
  rw [Model.sym,mul_add,cost_scaled A hs,h,mul_add,Complex.ofReal_add]

lemma error_scaled (A B : Model) (hs : 0 < s) (y : ℝ) :
    gauss s ↑(√s*y) * error A B s ↑(√s*y) =
      ↑(√(2*π)*((blockRisk A.S A.p s y + blockRisk A.S A.p s (-y)) -
        (blockRisk B.S B.p s y + blockRisk B.S B.p s (-y)))) := by
  rw [error,mul_sub,sym_scaled A hs,sym_scaled B hs,mul_sub,Complex.ofReal_sub]

end Low

end MMSE
