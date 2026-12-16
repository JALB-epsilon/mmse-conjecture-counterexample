import VEEnergy

/-! # Uniform integrability bounds for the derivative of the log likelihood -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat.Information
open Conditioning

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {u s S : ℝ}

private lemma product_bound (d z : ℝ) : |d*(d-z)| ≤ 2*d^2+z^2 := by
  rw [abs_le]
  constructor <;> linarith [sq_nonneg d,sq_nonneg z,sq_nonneg (d-z),sq_nonneg (d+z)]

private lemma scaled_bound (s a : ℝ) (p : ℝ × ℝ) :
    ‖√s * (K s a (√s*p.1+p.2) * ((√s*p.1+p.2-√s*a)*(p.1-a)))‖ ≤
      2*(K s a (√s*p.1+p.2) * residual s p a ^ 2) + K s a (√s*p.1+p.2) * p.2^2 := by
  let y := √s*p.1+p.2
  have he : √s * (K s a y * ((y-√s*a)*(p.1-a))) =
      K s a y * (residual s p a * (residual s p a-p.2)) := by
    unfold residual y
    ring
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (K_pos _ _ _)]
  exact (mul_le_mul_of_nonneg_left (product_bound _ _) (K_pos _ _ _).le).trans_eq (by
    unfold y; ring)

lemma scaled_direction (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) (p : ℝ × ℝ) :
    √s * ‖direction μ s p.1 (√s*p.1+p.2)‖ ≤
      marginal μ s (√s*p.1+p.2) * (2*energy μ s p + p.2^2) := by
  let y := √s*p.1+p.2
  have h₁ := (kernel_product (residual_int hi s p) s y).const_mul (2:ℝ)
  have h₂ := (kernel_sum μ s y).1.mul_const (p.2^2)
  have he : √s * ‖direction μ s p.1 y‖ = ‖√s * direction μ s p.1 y‖ := by
    rw [norm_mul,Real.norm_eq_abs (√s),abs_of_nonneg (Real.sqrt_nonneg s)]
  rw [he,direction,← integral_const_mul]
  refine (norm_integral_le_of_norm_le (h₁.add h₂)
    (ae_of_all _ (fun a => scaled_bound s a p))).trans ?_
  erw [integral_add h₁ h₂,integral_const_mul,integral_mul_const]
  unfold marginal y
  have hh := posterior_energy hi s p
  unfold marginal at hh
  linarith

lemma slope_bound (hi : Integrable (fun x : ℝ => x^2) μ)
    (hu : 0 < u) (hl : u ≤ s) (hr : s ≤ S) (p : ℝ × ℝ) :
    ‖slope μ s (p.1,√s*p.1+p.2)‖ ≤ (2*cap μ S p + p.2^2)/(2*u) := by
  have hs := hu.trans_le hl
  let y := √s*p.1+p.2
  have hp := marginal_pos μ s y
  have he := (Real.sq_sqrt hs.le).le.trans hr
  have hc := (energy_nonneg μ s p).trans (energy_le hi he p)
  have hd : 0 < 2*√s*marginal μ s y := by positivity
  change ‖direction μ s p.1 y/(2*√s*marginal μ s y)‖ ≤ _
  rw [norm_div,Real.norm_eq_abs (2*√s*marginal μ s y),abs_of_pos hd]
  calc
    _ ≤ (2*energy μ s p + p.2^2)/(2*s) := by
      rw [div_le_div_iff₀ hd (by positivity)]
      calc
        _ = 2*√s * (√s*‖direction μ s p.1 y‖) := by
          rw [← mul_assoc (2*√s),mul_assoc 2 (√s) (√s),← sq,Real.sq_sqrt hs.le,mul_comm]
        _ ≤ 2*√s * (marginal μ s y * (2*energy μ s p + p.2^2)) :=
          mul_le_mul_of_nonneg_left (scaled_direction hi s p) (by positivity)
        _ = _ := by ring
    _ ≤ (2*cap μ S p + p.2^2)/(2*s) := div_le_div_of_nonneg_right
      (by linarith [energy_le hi he p]) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma slope_majorant_int (hi : Integrable (fun x : ℝ => x^2) μ) (u S : ℝ) :
    Integrable (fun p : ℝ × ℝ => (2*cap μ S p + p.2^2)/(2*u)) (μ.prod noise) :=
  (((cap_int hi S).const_mul 2).add (noise_sq_int μ)).div_const _

end MMSE.Heat.Information
