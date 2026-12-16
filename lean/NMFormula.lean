import NMPosterior

/-! # Gaussian integral formula for the error curve -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw
open Component

lemma risk_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ => x^2) μ) (s y : ℝ) :
    risk μ s y = (∫ x, K s x y*x^2 ∂μ) -
      (∫ x, K s x y*x ∂μ)^2 / (∫ x, K s x y ∂μ) := by
  obtain ⟨h₀,hp⟩ := kernel_sum μ s y
  have h₁ := kernel_product ((MMSE.second hi).integrable (by norm_num)) s y
  have h₂ := kernel_product hi s y
  let m := average μ s y
  have he (x : ℝ) : K s x y*(x-m)^2 = K s x y*x^2 - K s x y*x*(2*m) + K s x y*m^2 := by ring
  change (∫ x, K s x y*(x-m)^2 ∂μ) = _
  simp_rw [he]
  erw [integral_add (h₂.sub (h₁.mul_const (2*m))) (h₀.mul_const (m^2)),
    integral_sub h₂ (h₁.mul_const (2*m)),integral_mul_const (2*m),integral_mul_const (m^2)]
  unfold m average
  field_simp
  ring

namespace Mix

variable {n : ℕ} (A : Mix n) {s : ℝ}

lemma scaled_zero (hs : 0 ≤ s) (y : ℝ) :
    ((∫ x, K s x y ∂A.law : ℝ):ℂ) =
      (density y:ℂ) * A.likelihood s (↑(√s*y:ℝ)) := by
  rw [A.integral (kernel_sum A.law s y).1,likelihood,Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Complex.ofReal_mul,weighted_zero hs,atom]
    ring

lemma scaled_one (hs : 0 ≤ s) (y : ℝ) :
    ((∫ x, K s x y*x ∂A.law : ℝ):ℂ) =
      (density y:ℂ) * A.first s (↑(√s*y:ℝ)) := by
  have h₁ := kernel_product ((MMSE.second A.second).integrable (by norm_num)) s y
  rw [A.integral h₁,first,Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Complex.ofReal_mul,weighted_one hs,atom]
    ring

lemma scaled_two (hs : 0 ≤ s) (y : ℝ) :
    ((∫ x, K s x y*x^2 ∂A.law : ℝ):ℂ) =
      (density y:ℂ) * A.moment2 s (↑(√s*y:ℝ)) := by
  rw [A.integral (kernel_product A.second s y),moment2,Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Complex.ofReal_mul,weighted_two hs,atom]
    ring

lemma scaled_risk (hs : 0 ≤ s) (y : ℝ) :
    (risk A.law s y:ℂ) = (density y:ℂ) * A.Q s (↑(√s*y:ℝ)) := by
  have hd := Complex.ofReal_ne_zero.mpr (density_pos y).ne'
  rw [risk_moments A.second,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,
    A.scaled_zero hs,A.scaled_one hs,A.scaled_two hs,Q,mul_sub,mul_pow,sq (density y:ℂ)]
  congr 1
  rw [mul_assoc,mul_div_mul_left _ _ hd,mul_div_assoc]

lemma scaled_kernel (hs : 0 < s) (y : ℝ) :
    Low.gauss s (↑(√s*y:ℝ)) * A.Q s (↑(√s*y:ℝ)) = ↑(√(2*π)*risk A.law s y) := by
  have h : -((√s*y)^2)/(2*s) = -y^2/2 := by
    rw [mul_pow,Real.sq_sqrt hs.le]
    field_simp
  have he : Low.gauss s (↑(√s*y:ℝ)) = ↑(Real.exp (-y^2/2)) := by
    rw [← h,Low.gauss,Complex.ofReal_exp]
    push_cast
    rfl
  rw [he,Complex.ofReal_mul (√(2*π)) (risk A.law s y),A.scaled_risk hs.le,← mul_assoc,← Complex.ofReal_mul,
    density,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

lemma formula (s : ℝ) (hs : 0 < s) :
    (∫ z : ℝ, Low.gauss s z * A.Q s z) = ((√(2*π*s) * mmse A.law s : ℝ) : ℂ) := by
  let F := fun z : ℝ => Low.gauss s z * A.Q s z
  have hr := Real.sqrt_pos.mpr hs
  have he : (∫ z, F z) = (√s:ℂ) * (∫ y : ℝ, F (√s*y)) := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr)]
    erw [Complex.real_smul]
    rw [Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'),one_mul]
  change (∫ z, F z) = _
  rw [he]
  simp only [F,A.scaled_kernel hs]
  erw [integral_complex_ofReal,integral_const_mul,← Complex.ofReal_mul,mmse,
    Real.sqrt_mul (by positivity : 0 ≤ 2*π),← mul_assoc,mul_comm (√s)]

end Mix

end MMSE.SamplingLaw
