import UQMoment
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Taylor approximation and exact quadrature of the truncated exponential -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Quadrature

open scoped Interval

def series (z : ℂ) (k : ℕ) := ∑ i ∈ Finset.range k, z ^ i / (i.factorial:ℂ)

lemma series_continuous (k : ℕ) : Continuous (fun z => series z k) := by
  unfold series
  fun_prop

lemma series_estimate (z : ℂ) (k : ℕ) :
    ‖Complex.exp z - series z k‖ ≤ Real.exp (Real.exp 1 * ‖z‖ - k) := by
  have ht : Tendsto (series z) atTop (𝓝 (Complex.exp z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  apply le_of_tendsto (((ht.sub_const (series z k)).norm).mul_const (Real.exp k))
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [series,Finset.sum_range_sub_sum_range hn]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg
    (show 0 ≤ Real.exp 1 * ‖z‖ by positivity) n)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun i => k ≤ i) (Finset.range n)) (fun i _ _ => by positivity))
  refine Finset.sum_le_sum fun i hi => ?_
  have hki : k ≤ i := (Finset.mem_filter.mp hi).2
  have he : Real.exp (k:ℝ) ≤ (Real.exp 1)^i := by
    rw [← Real.exp_nat_mul,mul_one]
    exact Real.exp_le_exp.mpr (by exact_mod_cast hki)
  rw [norm_div,norm_pow,Complex.norm_natCast,mul_pow]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  ring

variable {b : ℝ} {n k : ℕ} {t w : Vec n}

lemma series_identity (c : ℂ)
    (hm : ∀ j < k, (∫ y : ℝ in 0..b, y^j) = ∑ i, w i * t i ^ j) :
    (∫ y : ℝ in 0..b, series (c*y) k) = ∑ i, (w i:ℂ) * series (c*t i) k := by
  let f (i : ℕ) (y : ℝ) := (c^i/(i.factorial:ℂ))*((y^i:ℝ):ℂ)
  have he (x : ℝ) : series (c*x) k = ∑ i ∈ Finset.range k, f i x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    simp only [f,Complex.ofReal_pow]
    ring
  simp only [he,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum
    (fun i _ => (show Continuous (f i) by unfold f; fun_prop).intervalIntegrable _ _),
    Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold f
  refine (intervalIntegral.integral_const_mul (c^i/(i.factorial:ℂ))
    (fun x : ℝ => ((x^i:ℝ):ℂ)) (a:=0) (b:=b) (μ:=volume)).trans ?_
  erw [intervalIntegral.integral_ofReal (f:=fun x => x^i),hm i
    (Finset.mem_range.mp hi),Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_mul]; ring


lemma series_error (hb : 0 < b) (ht : ∀ i, t i ∈ Icc 0 b) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = b)
    (hm : ∀ j < k, (∫ y : ℝ in 0..b, y^j) = ∑ i, w i * t i ^ j)
    (c : ℂ) {R : ℝ}
    (hr : ∀ y ∈ Icc 0 b, ‖Complex.exp (c*y) - series (c*y) k‖ ≤ R) :
    ‖(∫ y : ℝ in 0..b, Complex.exp (c*y)) -
      ∑ i, (w i:ℂ)*Complex.exp (c*t i)‖ ≤ (2*b)*R := by
  let f (y : ℝ) := Complex.exp (c*y)
  let g (y : ℝ) := series (c*y) k
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := (series_continuous k).comp
    (show Continuous (fun y : ℝ => c*y) by fun_prop)
  have h₁ : ‖(∫ y in (0:ℝ)..b, f y) - ∫ y in (0:ℝ)..b, g y‖ ≤ R*b := by
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have hh (y : ℝ) (hy : y ∈ uIoc 0 b) : ‖f y-g y‖ ≤ R := by
      rw [uIoc_of_le hb.le] at hy
      exact hr _ (Ioc_subset_Icc_self hy)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans_eq
      (by rw [sub_zero,abs_of_pos hb])
  have h₂ : ‖(∑ i, (w i:ℂ)*g (t i)) - ∑ i, (w i:ℂ)*f (t i)‖ ≤ b*R := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g:=fun i => w i*R) (fun i _ => ?_)).trans_eq (by rw [← Finset.sum_mul,hs]))
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i),
      norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hr _ (ht i)) (hw i)
  change ‖(∫ y in (0:ℝ)..b, f y) - ∑ i, (w i:ℂ)*f (t i)‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ y in (0:ℝ)..b, g y) _).trans
  refine (add_le_add h₁ ?_).trans_eq (show R*b+b*R = 2*b*R by ring)
  exact (show (∫ y in (0:ℝ)..b, g y) = ∑ i, (w i:ℂ)*g (t i) from series_identity c hm)
    ▸ h₂

end Quadrature

end Inverse

end MMSE
