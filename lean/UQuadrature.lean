import UQSeries

/-! # Positive quadrature for a growing disk of complex frequencies -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


open scoped Interval

namespace Inverse

namespace Quadrature

def order (L : ℝ) := ⌈Real.exp 1 * 10^6 * L^3 + 10001*L⌉₊

lemma order_bound : ∀ᶠ L : ℝ in atTop, (order L : ℝ) + 1 ≤ Real.exp (L/2000) := by
  have ht := (Real.tendsto_exp_div_pow_atTop 3).comp
    (tendsto_id.atTop_div_const (show (0:ℝ) < 2000 by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop ((Real.exp 1 * 10^6 + 10003)*2000^3)),
    eventually_ge_atTop (1:ℝ)] with L he hL
  have hp : 0 < L := by linarith only [hL]
  change _ ≤ Real.exp (L/2000) / (L/2000)^3 at he
  rw [le_div_iff₀ (by positivity)] at he
  have h₀ : Real.exp 1 * 10^6 * L^3 + 10001*L ≥ 0 := by positivity
  have h : L ≤ L^3 := le_self_pow₀ hL (by decide)
  have he' : Real.exp 1 * 10^6 * L^3 + 10003*L^3 ≤ Real.exp (L/2000) :=
    le_trans (le_of_eq (by ring)) he
  unfold order
  refine (add_le_add_left (Nat.ceil_lt_add_one h₀).le 1).trans ?_
  linarith only [he',hL,h]

lemma small_tail {L : ℝ} (hL : 0 < L) {c : ℂ} (hc : ‖c‖ ≤ 10^7*L^2)
    (y : ℝ) (hy : y ∈ Icc 0 (L/10)) :
    ‖Complex.exp (c*y) - series (c*y) (order L)‖ ≤ Real.exp (-(10001*L)) := by
  refine (series_estimate _ _).trans (Real.exp_le_exp.mpr ?_)
  have hh : ‖c*y‖ ≤ 10^6 * L^3 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]
    exact (mul_le_mul hc hy.2 hy.1 (by positivity)).trans_eq (by ring)
  unfold order
  linarith only [Nat.le_ceil (Real.exp 1 * 10^6 * L^3 + 10001*L),
    mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le]

end Quadrature

/-- For all large L, a single positive rule works simultaneously throughout
the complex disk of frequencies. -/
theorem local_quadrature : ∀ᶠ L : ℝ in atTop, LocalQuadrature L := by
  filter_upwards [Quadrature.order_bound,eventually_gt_atTop (0:ℝ)] with L horder hL
  have hb : 0 < L/10 := by positivity
  obtain ⟨n,t,w,hn,ht,hw,hs,hm⟩ := Quadrature.moments hb (Quadrature.order L)
  refine ⟨n,t,w,le_trans (by exact_mod_cast hn) horder,ht,hw,hs,fun c hc => ?_⟩
  refine (Quadrature.series_error hb ht hw hs hm c (Quadrature.small_tail hL hc)).trans ?_
  have h : 2 * (L/10) ≤ Real.exp L := by linarith only [Real.add_one_le_exp L,hL]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end Inverse

end MMSE
