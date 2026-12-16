import UDGuard

/-! # Normalization of the physical Gaussian integral -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {P Q : Cloud} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → Cloud}

namespace Cloud

private lemma kernel_real (ht : 0 < t) (x y : ℝ) :
    gk t y x = √(2*π) * K t x (√t*y) := by
  rw [K_eq, mul_inv_cancel_left₀ (by positivity), ← mul_sub, mul_pow,
    Real.sq_sqrt ht.le, gk]
  congr 1
  ring

private lemma weighted_real (P : Cloud) (ht : 0 < t) (x y : ℝ) :
    (P.w x : ℂ) * ek t y x = ((√(2*π) * scores P.w t (√t*y) x : ℝ) : ℂ) := by
  rw [ek_real, kernel_real ht, scores, mul_left_comm, ← Complex.ofReal_mul]

lemma m_real (P : Cloud) (ht : 0 < t) (y : ℝ) :
    P.m t y = (center P.S (scores P.w t (√t*y)) : ℂ) := by
  have hd : (↑(√(2*π)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [m, N, D, weighted_real P ht, center, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hd

lemma R_real (P : Cloud) (ht : 0 < t) (y : ℝ) :
    P.R t y = ((√(2*π) * blockRisk P.S P.w t (√t*y) : ℝ) : ℂ) := by
  simp only [R, weighted_real P ht, m_real P ht, blockRisk, energy, atPoint,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_pow,
    Finset.mul_sum, mul_assoc]

/-- Physical integration and the positive real Gaussian channel agree at every
positive signal strength, including for unnormalized finite clouds. -/
theorem B_real (P : Cloud) (ht : 0 < t) :
    P.B (t : ℂ) = ((t * P.value t : ℝ) : ℂ) := by
  have h : (∫ y : ℝ, P.R t y) =
      ((√(2*π) * ((√t)⁻¹ * P.value t) : ℝ) : ℂ) := by
    simp_rw [P.R_real ht]
    erw [integral_complex_ofReal, integral_const_mul,
      Measure.integral_comp_mul_left, abs_of_pos (by positivity), smul_eq_mul]
    rfl
  rw [B, h, prefactor_real ht, ← Complex.ofReal_mul]
  congr 1
  field_simp

lemma B_exp (P : Cloud) (x : ℝ) : P.B (Complex.exp x) = (P.profile x : ℂ) := by
  rw [← Complex.ofReal_exp]
  exact P.B_real (Real.exp_pos x)

end Cloud

end Inverse

end MMSE
