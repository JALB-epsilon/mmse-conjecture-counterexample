import UEMatch
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-! # Uniform cancellation from a Cauchy estimate in the scaled site coordinate -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real
namespace MMSE.Inverse.Cloud

private def cauchyCoef (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0

variable {P Q : Cloud} {a d r C : ℝ} {n : ℕ} {f : ℂ → ℂ}

private lemma coef_le (hf : Differentiable ℂ f)
    (hb : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ C) (j : ℕ) :
    ‖cauchyCoef f j‖ ≤ C * (1/2)^j := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0:ℝ) < 2) (hf.diffContOnCl (s:=ball (0:ℂ) 2))
    (fun z hz => hb z (by simpa only [mem_sphere,dist_zero_right] using (mem_sphere.mp hz).le))
  rw [cauchyCoef,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),
    one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc]
  exact h

/-- The radius 2 makes the tail bound independent of the order of cancellation. -/
private lemma cauchy_remainder (hf : Differentiable ℂ f) (hc : 0 ≤ C)
    (hb : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ C) {w : ℂ} (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖f w - ∑ j ∈ Finset.range k, cauchyCoef f j * w^j‖ ≤ 2*C*‖w‖^k := by
  have hz : w ∈ ball (0:ℂ) 2 := by simpa [mem_ball] using hw.trans_lt (by norm_num : (1:ℝ) < 2)
  have hs : HasSum (fun j => cauchyCoef f j * w^j) (f w) := by
    refine (Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz).congr_fun fun j => ?_
    simp only [cauchyCoef,smul_eq_mul,sub_zero]
    ring
  have he := hs.summable.sum_add_tsum_nat_add k
  rw [hs.tsum_eq] at he
  rw [← he, add_sub_cancel_left]
  have hh : HasSum (fun j : ℕ => C*‖w‖^k * (1/2)^j) (2*C*‖w‖^k) := by
    have h := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
      (by norm_num)).mul_left (C*‖w‖^k)
    convert h using 1
    ring
  have ht (j : ℕ) : ‖cauchyCoef f (j+k) * w^(j+k)‖ ≤ C * ‖w‖^k * (1/2)^j := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ C*(1/2)^j * ‖w‖^k := mul_le_mul
        ((coef_le hf hb _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right j k)) hc))
        (pow_le_pow_of_le_one (norm_nonneg _) hw (Nat.le_add_left k j))
        (by positivity) (by positivity)
      _ = _ := by ring
  exact (Summable.of_norm_bounded hh.summable ht).hasSum.norm_le_of_bounded hh ht

/-- The variation of the signed mass increment can be retained when controlling the tail. -/
lemma Matched.analytic_bound (h : P.Matched Q a d n) (hr : 0 ≤ r) (hd : r*d ≤ 1)
    (hf : Differentiable ℂ f) (hc : 0 ≤ C) (hb : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ C) :
    ‖(∑ u ∈ P.S, (P.w u : ℂ) * f ((r * (u-a) : ℝ) : ℂ)) -
      ∑ u ∈ Q.S, (Q.w u : ℂ) * f ((r * (u-a) : ℝ) : ℂ)‖ ≤
      2*C*(r*d)^n * P.variation Q := by
  rw [← variation_sum,← sub_zero (∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) *
    f ((r*(u-a) : ℝ) : ℂ)),← h.cancel r (cauchyCoef f),← Finset.sum_sub_distrib]
  unfold variation
  rw [Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun u hu => ?_)
  have hw : ‖((r * (u-a) : ℝ) : ℂ)‖ ≤ r*d := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (h.radius hu) hr
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm |P.w u-Q.w u|]
  exact mul_le_mul_of_nonneg_right ((cauchy_remainder hf hc hb (hw.trans hd) n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity)))
    (abs_nonneg _)

end MMSE.Inverse.Cloud
