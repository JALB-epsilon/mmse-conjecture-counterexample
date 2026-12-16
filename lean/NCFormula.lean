import NCFunctional

/-! # Gaussian coordinates for a square-integrable input -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ}

private def score (μ : Measure ℝ) (k : ℕ) (s y : ℝ) :=
  ∫ x, K s x y * x^k ∂μ

private lemma risk_eq (hμ : Integrable (fun x : ℝ => x^2) μ) (s y : ℝ) :
    risk μ s y = score μ 2 s y - (score μ 1 s y)^2 / score μ 0 s y := by
  obtain ⟨hi,hp⟩ := kernel_sum μ s y
  have h₁ := kernel_product ((second hμ).integrable (by norm_num)) s y
  have h₂ := kernel_product hμ s y
  let v := average μ s y
  have h : ∀ x : ℝ, K s x y * (x - v)^2 =
      K s x y*x^2 - 2*v*(K s x y*x) + v^2*K s x y := by
    intro x
    ring
  change (∫ x, K s x y*(x-v)^2 ∂μ) = _
  simp only [h, score, pow_one, pow_zero, mul_one]
  rw [integral_add (h₂.sub' (h₁.const_mul (2*v))) (hi.const_mul (v^2)),
    integral_sub h₂ (h₁.const_mul (2*v)), integral_const_mul, integral_const_mul]
  dsimp only [v, average]
  field_simp
  ring

private lemma kernel_scaled (hs : 0 < s) (x y : ℝ) :
    Low.gauss s ↑(√s*y) * tilt s ↑(√s*y) x = ↑(√(2*π)*K s x y) := by
  have h : Real.exp (-((√s*y)^2)/(2*s)) * Real.exp (x*(√s*y)-s*x^2/2) =
      √(2*π)*K s x y := by
    rw [K_eq, mul_inv_cancel_left₀ (by positivity), ← Real.exp_add]
    congr 1
    rw [mul_pow, Real.sq_sqrt hs.le, show -(s*y^2)/(2*s) = -y^2/2 by field_simp]
    linear_combination x^2/2 * Real.sq_sqrt hs.le
  simp only [← h, Low.gauss, tilt, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  rfl

omit [IsProbabilityMeasure μ] in
private lemma moment_scaled (μ : Measure ℝ) (k : ℕ) (hs : 0 < s) (y : ℝ) :
    Low.gauss s ↑(√s*y) * moment μ k s ↑(√s*y) = ↑(√(2*π)*score μ k s y) := by
  erw [moment, score, ← integral_const_mul (L:=ℂ), ← integral_const_mul (L:=ℝ),
    ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_assoc, kernel_scaled hs]
  push_cast
  ring

private lemma scale_sq_div (a b c : ℂ) :
    a * (b^2 / c) = (a*b)^2 / (a*c) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hc : c = 0
  · simp [hc]
  field_simp

private lemma scaled (hμ : Integrable (fun x : ℝ => x^2) μ) (hs : 0 < s) (y : ℝ) :
    Low.gauss s ↑(√s*y) * Q μ s ↑(√s*y) = ↑(√(2*π)*risk μ s y) := by
  rw [Q, mul_sub, scale_sq_div, moment_scaled μ 2 hs, moment_scaled μ 1 hs,
    moment_scaled μ 0 hs, risk_eq hμ, mul_sub]
  push_cast
  rw [← scale_sq_div]

lemma formula (hμ : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) (hs : 0 < s) :
    (∫ z : ℝ, Low.gauss s z * Q μ s z) = ((√(2*π*s) * mmse μ s : ℝ) : ℂ) := by
  let f (z : ℝ) := Low.gauss s z * Q μ s z
  have hp := Real.sqrt_pos.mpr hs
  have h : (∫ z : ℝ, Low.gauss s z * Q μ s z) = (√s : ℂ) * ∫ y : ℝ, f (√s * y) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp)]
    erw [Complex.real_smul, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  rw [h]
  simp only [f, scaled hμ hs]
  erw [integral_complex_ofReal, integral_const_mul, ← Complex.ofReal_mul,
    ← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2*π), mul_comm (√s)]
  rfl

end CompactLaw

end SamplingLaw

end MMSE
