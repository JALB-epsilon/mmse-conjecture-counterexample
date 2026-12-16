import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # The Gaussian channel and its conditional squared loss -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

abbrev noise := gaussianReal 0 1

def K (s x y : ℝ) : ℝ := gaussianPDFReal (√s*x) 1 y

def obs (X Z : Ω → ℝ) (s : ℝ) := fun ω => √s*X ω + Z ω

def estimator (P : Measure Ω) (X Z : Ω → ℝ) (s : ℝ) :=
  P[X | MeasurableSpace.comap (obs X Z s) inferInstance]

def curve (P : Measure Ω) (X Z : Ω → ℝ) (s : ℝ) :=
  ∫ ω, (X ω-estimator P X Z s ω)^2 ∂P

def cost (μ : Measure ℝ) (s y v : ℝ) :=
  ∫ x : ℝ, K s x y*(x-v)^2 ∂μ

def average (μ : Measure ℝ) (s y : ℝ) :=
  (∫ x : ℝ, K s x y*x ∂μ)/(∫ x : ℝ, K s x y ∂μ)

def risk (μ : Measure ℝ) (s y : ℝ) := cost μ s y (average μ s y)

def mmse (μ : Measure ℝ) (s : ℝ) := ∫ y, risk μ s y

structure Channel (P : Measure Ω) (X Z : Ω → ℝ) (μ : Measure ℝ) : Prop where
  input : HasLaw X μ P
  gaussian : HasLaw Z noise P
  indep : IndepFun X Z P
  measurable : Measurable X
  noise_measurable : Measurable Z
  finite : Integrable (fun x : ℝ => x^2) μ

lemma K_pos (s x y : ℝ) : 0 < K s x y := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma K_cont (s : ℝ) : Continuous (fun z : ℝ × ℝ => K s z.1 z.2) := by
  simp only [K,gaussianPDFReal,NNReal.coe_one,mul_one]
  fun_prop

lemma K_eq (s x y : ℝ) :
    K s x y = (√(2*π))⁻¹*Real.exp (-(y-√s*x)^2/2) := by
  simp [K,gaussianPDFReal]

lemma K_le (s x y : ℝ) : K s x y ≤ (√(2*π))⁻¹ := by
  rw [K_eq]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y-√s*x)]))

lemma K_integral (s x : ℝ) : (∫ y, K s x y) = 1 :=
  integral_gaussianPDFReal_eq_one _ one_ne_zero

lemma K_int (s x : ℝ) : Integrable (K s x) :=
  integrable_gaussianPDFReal _ _


end MMSE
