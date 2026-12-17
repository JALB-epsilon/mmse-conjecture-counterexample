import Mathlib.MeasureTheory.Integral.Gamma
import UMAsymptotic

/-! Check the numerical margins of the two shifted lines in section 5 and
the exact complex constant (including its sign) in the displayed limit. -/
open MeasureTheory Set Filter
open scoped Real Topology
open Complex (I)
open MMSE.Inverse.Mellin
namespace ResidueAudit

theorem shifted_line (x N r : ℝ) (hx : 0 < x) :
    x/1000 - 4.9*N^2/x - 0.49*r^2/x - 0.3*(x/2-N-r)
    ≤ -1.06*N - (x+r)/1000 := by
  norm_num
  field_simp
  linear_combination 490000000 * sq_nonneg (N - (34/245)*x) +
     49000000 * sq_nonneg (r - (301/980)*x) + (50000 * 14519 / 980) * sq_nonneg x

theorem horizontal (u : ℝ) (hu : 0 ≤ u) :
    1.2 + 0.02*u ≤ (2.9+0.24*u^2)/(1+u) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+u)]
  nlinarith only [sq_nonneg (u - 61/22)]

theorem moment :
    (∫ v in Ioi (0:ℝ), quad (1/π) v) = π^2/4 := by
  have g := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ)<2)
      (by norm_num : (-1:ℝ)<2) (by positivity : (0:ℝ)<1/π)
  simp only [Real.rpow_two] at g
  have hp : (1/π)^(-((2:ℝ)+1)/2) = π * √π := by
    rw [one_div, Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le,
      show -(-((2:ℝ)+1)/2) = 1+1/2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  unfold quad
  rw [g,hp, show ((2:ℝ)+1)/2 = 1/2+1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),Real.Gamma_one_half_eq]
  linear_combination π/4 * Real.sq_sqrt Real.pi_pos.le

theorem exact_constant :
    8 * (π : ℂ) * I * amplitude = 4 * (π : ℂ)^3 * (1-I) := by
  unfold amplitude
  simp_rw [shape_zero]
  erw [integral_const_mul, integral_ofReal (𝕜:=ℂ)]
  erw [moment, direction]
  change 8 * (π : ℂ) * I * ((1-I) * ((1-I)^2 * (↑(π^2/4 : ℝ) : ℂ))) = _
  norm_num
  linear_combination (2 * (π:ℂ)^3 * (-I^2 + 3*I - 2)) * Complex.I_sq

/-- An epsilon statement for every point of the actual moving rectangles. -/
theorem uniform_limit (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.re-N^2/π| ≤ 250000 → |ζ.im| ≤ 250000 →
      ‖(((N:ℂ) * ↑(√N)) / ((2 * ((N:ℂ) - π*I)) ^ (-1/2-I*ζ))) *
         tail N ζ (logistic N) - 4 * (π:ℂ)^3 * (1-I)‖ < ε := by
  have h := asymptotic (B:=250000) (T:=250000)
  rw [exact_constant] at h
  have t := frame_out (h.eventually (Metric.ball_mem_nhds _ he))
  simpa only [Metric.mem_ball, dist_eq_norm, normal, lead, pole_zero, offset, expo] using t

#print axioms shifted_line
#print axioms horizontal
#print axioms exact_constant
#print axioms uniform_limit
end ResidueAudit
