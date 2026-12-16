import UDGuard

/-! # Uniform posterior displacement for complex signal levels -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {P Q : Cloud} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → Cloud}

private lemma tail_exp (ht : 2*A ≤ t) :
    t * Real.exp (-t) ≤ 2 * Real.exp (-A) := by
  calc
    _ ≤ (2 * Real.exp (t/2)) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t/2)]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

/-- A single Gaussian term with large excess squared distance pays for its
own linear growth using half the excess in the exponential. -/
private lemma one_site (hS : 0 < S) (hA : 0 < A) (x y u : ℝ) :
    gk S y x * (√S * |y-x|) ≤
      gk S y x * (√S * |y-u| + 1 + 2*A) + 2 * Real.exp (-A) * gk S y u := by
  let a := √S * |y-x|
  let b := √S * |y-u|
  let t := (a^2 - b^2) / 2
  have hb : 0 ≤ b := by unfold b; positivity
  have hbound : a ≤ b + 1 + max 0 t := by
    rcases le_total a b with h|h
    · linarith [le_max_left (0 : ℝ) t]
    · have hsq : (a-b)^2 ≤ a^2-b^2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]
      have ht : a ≤ b + 1 + t := by unfold t; nlinarith [sq_nonneg (a-b-1)]
      exact ht.trans (by gcongr; exact le_max_right _ _)
  by_cases ht : t ≤ 2*A
  · exact (mul_le_mul_of_nonneg_left
      (hbound.trans (add_le_add_right (max_le (by positivity) ht) _)) (gk_pos S y x).le).trans
      (le_add_of_nonneg_right (by have := gk_pos S y u; positivity))
  have ht' := le_of_not_ge ht
  rw [max_eq_right (by linarith : 0 ≤ t)] at hbound
  have he : gk S y x = gk S y u * Real.exp (-t) := by
    rw [gk, gk, ← Real.exp_add]
    unfold t a b
    rw [mul_pow, mul_pow, Real.sq_sqrt hS.le, sq_abs, sq_abs]
    congr 1
    ring
  calc
    _ ≤ gk S y x * (b + 1 + 2*A + t) :=
      mul_le_mul_of_nonneg_left (by change a ≤ _; linarith) (gk_pos _ _ _).le
    _ = gk S y x * (b + 1 + 2*A) + t * Real.exp (-t) * gk S y u := by rw [he]; ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (tail_exp ht') (gk_pos S y u).le)

namespace Cloud

private lemma scaled_distance (hP : P.Controlled A) (hA : 0 < A) (hS : 0 < S)
    (y : ℝ) (hu : u ∈ P.S) :
    (∑ x ∈ P.S, P.w x * gk S y x * (√S * |y-x|)) ≤
      P.Dpos S y * (√S * |y-u| + 5 + 2*A) := by
  have hu' : Real.exp (-A) * gk S y u ≤ P.Dpos S y :=
    (mul_le_mul_of_nonneg_right (hP.floor u hu) (gk_pos S y u).le).trans
      (Finset.single_le_sum (f := fun x => P.w x * gk S y x)
        (fun x hx => mul_nonneg (P.pos x hx).le (gk_pos S y x).le) hu)
  calc
    _ ≤ ∑ x ∈ P.S, (P.w x * gk S y x * (√S * |y-u| + 1 + 2*A) +
        P.w x * (2 * Real.exp (-A) * gk S y u)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      simpa only [mul_add, mul_assoc] using
        (mul_le_mul_of_nonneg_left (one_site hS hA x y u) (P.pos x hx).le)
    _ = P.Dpos S y * (√S * |y-u| + 1 + 2*A) +
        P.total * (2 * Real.exp (-A) * gk S y u) := by
      rw [Finset.sum_add_distrib, Dpos, total, Finset.sum_mul, Finset.sum_mul]
    _ ≤ _ := by
      have hc := mul_le_mul_of_nonneg_right hP.total_le
        (show 0 ≤ 2 * Real.exp (-A) * gk S y u by have := gk_pos S y u; positivity)
      linarith only [hc, hu']

private lemma numerator_bound (hP : P.Controlled A) (hA : 0 < A) (hp : 0 < s.re)
    (y : ℝ) (hu : u ∈ P.S) :
    √s.re * ‖P.N s y - P.D s y * y‖ ≤ P.Dpos s.re y * (√s.re * |y-u| + 5 + 2*A) := by
  rw [N, D, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  refine le_trans ?_ (scaled_distance hP hA hp y hu)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [← mul_sub, norm_mul, norm_mul, ek_norm, Complex.norm_real,
    Real.norm_of_nonneg (P.pos x hx).le, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm]
  exact le_of_eq (by ring)

private lemma mean_poly (hA : 16 ≤ A) (ht : 0 ≤ t) :
    4*A*(t+5+2*A) ≤ 1000*A^2*(1+t) := by
  have ha : 0 ≤ A := by linarith
  have hb : 0 ≤ A^2 - A := by nlinarith
  nlinarith [mul_nonneg hb ht, mul_nonneg ha ht]

/-- Uniform control of the displacement of the complex posterior mean relative
to any fixed atom. This version needs only a denominator estimate at the given signal. -/
lemma Guarded.m_bound (hg : P.Guarded (2*A) s) (hP : P.Controlled A) (hA : 16 ≤ A)
    (hp : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re) (y : ℝ) (hu : u ∈ P.S) :
    √‖s‖ * ‖P.m s y - (y : ℂ)‖ ≤ 1000*A^2*(1 + √s.re * |y-u|) := by
  have hs : √‖s‖ ≤ 2*√s.re := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [Real.sq_sqrt hp.le]⟩
  rw [m, div_sub' (hg.D_ne y), norm_div, ← mul_div_assoc,
    div_le_iff₀ (norm_pos_iff.mpr (hg.D_ne y))]
  calc
    _ ≤ 2 * √s.re * ‖P.N s y - P.D s y * y‖ :=
      mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ ≤ 2 * (P.Dpos s.re y * (√s.re * |y-u| + 5 + 2*A)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (numerator_bound hP (by linarith) hp y hu) (by norm_num)
    _ ≤ 2 * (2*A * ‖P.D s y‖ * (√s.re * |y-u| + 5 + 2*A)) := by
      have ha : 0 < A := by linarith
      gcongr
      exact hg y
    _ = 4*A*(√s.re * |y-u| + 5 + 2*A) * ‖P.D s y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mean_poly hA (by positivity)) (norm_nonneg _)

end Cloud

end Inverse

end MMSE
