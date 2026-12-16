import UCLimit

/-! # Mellin representation and signal rescaling -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

variable {h M : ℝ} {n : ℕ}

namespace Mellin

open Complex (I)

def weighted (ζ : ℂ) (F : ℂ → ℂ) (s : ℂ) := s^(-1 - I*ζ) * F s

lemma power_wave (ζ : ℂ) (hu : 0 < u) :
    (u : ℂ)^(-1 - I*ζ) = wave ζ u / (u : ℂ) := by
  rw [wave, show -1 - I*ζ = -I*ζ-1 by ring,
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hu.ne'), Complex.cpow_one]

lemma wave_product (ζ : ℂ) (hN : 0 < N) (hu : 0 < u) :
    (N : ℂ)^(I*ζ) * wave ζ (N*u) = wave ζ u := by
  rw [wave, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hN.le hu.le,
    ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hN.ne'),
    show I*ζ + -I*ζ = 0 by ring, Complex.cpow_zero, one_mul]
  rfl

lemma wave_exp (ζ : ℂ) (x : ℝ) :
    wave ζ (Real.exp x) = Complex.exp (-I * ζ * x) := by
  rw [wave, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]

end Mellin

namespace Pattern
open Complex (I)
variable (p : Pattern k d)

lemma real_profile (N x : ℝ) : p.complexDiff N (Real.exp x) = (p.diff N x : ℂ) := by
  rw [complexDiff, Cloud.B_real _ (Real.exp_pos x), Cloud.B_real _ (Real.exp_pos x)]
  simp only [diff, Cloud.profile, Complex.ofReal_sub]

theorem score_mellin (N : ℝ) (ζ : ℂ) :
    p.score N ζ = ∫ t : ℝ in Ioi 0, Mellin.weighted ζ (p.complexDiff N) t := by
  rw [← Real.range_exp, ← image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  unfold score
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Mellin.weighted, p.real_profile, Mellin.power_wave ζ (Real.exp_pos x),
    Mellin.wave_exp, abs_of_pos (Real.exp_pos x)]
  erw [Complex.real_smul]
  have hx := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  field_simp

private lemma scaled_wave (M : ℝ) (ζ : ℂ) (hN : 0 < N) (hu : 0 < u) :
    Mellin.wave ζ u * p.normalized M (N*u) =
      ((N : ℂ)^(I*ζ) / (tiny p.base M : ℂ)) *
        Mellin.weighted ζ (p.complexDiff M) ((N*u : ℝ) : ℂ) := by
  rw [normalized, Mellin.weighted, Mellin.power_wave ζ (mul_pos hN hu),
    ← Mellin.wave_product ζ hN hu, Complex.ofReal_mul (tiny p.base M)]
  ring

lemma scaled_single_integral (M : ℝ) (ζ : ℂ) (hN : 0 < N) :
    (∫ u : ℝ in Ioi 0, Mellin.wave ζ u * p.normalized M (N*u)) =
      (N : ℂ)^(-1+I*ζ) * (p.score M ζ / (tiny p.base M : ℂ)) := by
  have he : (∫ u : ℝ in Ioi 0, Mellin.wave ζ u * p.normalized M (N*u)) =
      (∫ u : ℝ in Ioi 0, ((N : ℂ)^(I*ζ) / (tiny p.base M : ℂ)) *
        Mellin.weighted ζ (p.complexDiff M) ((N*u : ℝ) : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hu => p.scaled_wave M ζ hN hu)
  rw [he, p.score_mellin, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hN.ne'),
    Complex.cpow_neg_one]
  erw [integral_const_mul, integral_comp_mul_left_Ioi
    (fun t : ℝ => Mellin.weighted ζ (p.complexDiff M) t) 0 hN,
    mul_zero, Complex.real_smul, Complex.ofReal_inv]
  ring

end Pattern

end Inverse

end MMSE
