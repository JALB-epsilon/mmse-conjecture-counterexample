import UMSetup
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Separation of the Mellin integrand and elementary power estimates -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval
namespace MMSE.Inverse.Mellin
open Complex (I)

def line (x y : ℝ) : ℂ := (x:ℂ) + y * I

@[simp] lemma line_re (x y : ℝ) : (line x y).re = x := by simp [line]
@[simp] lemma line_im (x y : ℝ) : (line x y).im = y := by simp [line]
@[simp] lemma line_zero (x : ℝ) : line x 0 = x := by simp [line]

def level (N z : ℝ) := N + Real.log (Real.cosh z)

def expo (ζ : ℂ) : ℂ := -1/2 - I*ζ

def den (a : ℝ) (s : ℂ) : ℂ := 1 + Complex.exp (s/2 - a)

def num (ζ : ℂ) (z : ℝ) (s : ℂ) : ℂ :=
  s ^ expo ζ * Complex.exp (-(z:ℂ)^2 / (2*s)) * (Real.tanh z : ℂ)^2

def kernel (N : ℝ) (ζ : ℂ) (z : ℝ) (s : ℂ) : ℂ :=
  num ζ z s / den (level N z) s

def height : ℝ := 5 * π

def start (N : ℝ) := 3 * N / 2

lemma height_pos : 0 < height := by unfold height; positivity

lemma height_le : height ≤ 20 := by unfold height; linarith [Real.pi_lt_four]

lemma level_ge (N z : ℝ) : N ≤ level N z :=
  le_add_of_nonneg_right (Real.log_nonneg (Real.one_le_cosh z))

lemma level_le (N z : ℝ) : level N z ≤ N + |z| := by
  apply add_le_add le_rfl
  rw [Real.log_le_iff_le_exp (Real.cosh_pos _),Real.cosh_eq]
  have h := Real.exp_le_exp.mpr (le_abs_self z)
  have h' := Real.exp_le_exp.mpr (neg_le_abs z)
  linarith

lemma expo_re (ζ : ℂ) : (expo ζ).re = ζ.im-1/2 := by
  simp [expo]
  ring

lemma expo_im (ζ : ℂ) : (expo ζ).im = -ζ.re := by simp [expo]

lemma kernel_integral (N : ℝ) (ζ : ℂ) {s : ℂ} (hs : s ≠ 0) :
    s ^ (-1-I*ζ) * logistic N s = ∫ z : ℝ, kernel N ζ z s := by
  rw [logistic,← mul_assoc,← Complex.cpow_add _ _ hs,
    show -1 - I*ζ + 1/2 = expo ζ by unfold expo; ring]
  erw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by unfold kernel num den level; ring)

lemma cpow_norm {s : ℂ} (hs : s ≠ 0) (ζ : ℂ) :
    ‖s^expo ζ‖ = Real.exp (Real.log ‖s‖ * (ζ.im-1/2) + ζ.re * s.arg) := by
  rw [Complex.cpow_def_of_ne_zero hs,Complex.norm_exp,Complex.mul_re,Complex.log_re,
    Complex.log_im,expo_re,expo_im]
  congr 1
  ring

/-- Uniform power loss expressed as a small exponential in a real scale. -/
def slack (B : ℝ) := (|B|+1) * Real.log (8000*(|B|+1))

lemma cpow_bound {B x : ℝ} {ζ s : ℂ} (hζ : |ζ.im| ≤ B) (hl : 1 ≤ ‖s‖)
    (hu : ‖s‖ ≤ 8*x) :
    ‖s^expo ζ‖ ≤ Real.exp (slack B + x/1000 + ζ.re * s.arg) := by
  have h0 : 0 < ‖s‖ := by linarith
  have h : 0 < |B|+1 := by positivity
  have ht := Real.log_le_sub_one_of_pos (show 0 < ‖s‖/(8000*(|B|+1)) by positivity)
  rw [Real.log_div h0.ne' (by positivity)] at ht
  have h₁ : (|B|+1) * (‖s‖/(8000*(|B|+1))) = ‖s‖/8000 := by field_simp
  rw [cpow_norm (norm_pos_iff.mp h0),Real.exp_le_exp]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ Real.log ‖s‖ * (|B|+1) := mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp hζ).2,le_abs_self B]) (Real.log_nonneg hl)
    _ ≤ _ := by
      unfold slack
      linarith [mul_le_mul_of_nonneg_left ht h.le]

lemma cpow_bound_fixed {x : ℝ} {s : ℂ} (ζ : ℂ) (hl : 1 ≤ ‖s‖) (hu : ‖s‖ ≤ 8*x) :
    ‖s^expo ζ‖ ≤ Real.exp (slack |ζ.im| + x/1000 + |ζ.re| * π) := by
  refine (cpow_bound (ζ:=ζ) le_rfl hl hu).trans (Real.exp_le_exp.mpr (add_le_add le_rfl ?_))
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact Complex.abs_arg_le_pi _)

end MMSE.Inverse.Mellin
