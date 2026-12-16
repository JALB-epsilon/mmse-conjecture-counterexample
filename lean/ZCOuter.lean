import ZSetup

/-! # Nonvanishing regions for the finite Gaussian denominator -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Model

variable (A : Model)

private lemma tilt_arg (t x : ℝ) (z : ℂ) :
    (x : ℂ) * z - (-(t : ℂ)) * (x : ℂ)^2 / 2 =
      (x : ℂ) * z + ((t * x^2 / 2 : ℝ) : ℂ) := by
  push_cast
  ring

private lemma tilt_norm_neg (t : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ A.S) :
    ‖A.tilt (-(t : ℂ)) z x‖ = A.p x * Real.exp (x * z.re + t * x^2 / 2) := by
  rw [tilt, tilt_arg, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (A.mass_pos x hx)]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

private lemma bright_one {z : ℂ} (hc : ∀ x ∈ A.S, 0 < Real.cos (x * z.im)) (t : ℝ) :
    A.moment 0 (-(t : ℂ)) z ≠ 0 := by
  have h : 0 < (A.moment 0 (-(t : ℂ)) z).re := by
    simp only [moment, pow_zero, mul_one, Complex.re_sum]
    refine Finset.sum_pos ?_ ⟨A.R, A.right⟩
    intro x hx
    rw [tilt, tilt_arg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_re]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact mul_pos (A.mass_pos x hx) (mul_pos (Real.exp_pos _) (hc x hx))
  intro e
  rw [e, Complex.zero_re] at h
  exact lt_irrefl _ h

/-- Positive real parts of all tilted atoms exclude zeros for both signs. -/
lemma bright {z : ℂ} (hc : ∀ x ∈ A.S, 0 < Real.cos (x * z.im)) (t : ℝ) :
    A.moment 0 (-(t : ℂ)) z ≠ 0 ∧ A.moment 0 (-(t : ℂ)) (-z) ≠ 0 := by
  refine ⟨A.bright_one hc t, A.bright_one (fun x hx => ?_) t⟩
  rw [Complex.neg_im, mul_neg, Real.cos_neg]
  exact hc x hx

private lemma tail_small {r : ℝ} (hr : r ∈ A.S) :
    ∀ᶠ y : ℝ in atTop, (∑ x ∈ A.S.erase r, A.p x * Real.exp (-|x - r| * y)) < A.p r := by
  have h (x : ℝ) (hx : x ∈ A.S.erase r) :
      Tendsto (fun y : ℝ => A.p x * Real.exp (-|x - r| * y)) atTop (𝓝 0) := by
    have hn : -|x - r| < 0 := neg_neg_of_pos
      (abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx)))
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hn)).const_mul (A.p x)
  have hsum := tendsto_finset_sum (A.S.erase r) h
  simp only [Finset.sum_const_zero] at hsum
  exact hsum.eventually_lt_const (A.mass_pos r hr)

private lemma endpoint_dominates {r : ℝ} (hr : r ∈ A.S) (hr' : |r| = A.R)
    {z : ℂ} (hz : ∀ x ∈ A.S, (x - r) * z.re = -|x - r| * |z.re|)
    (hsmall : (∑ x ∈ A.S.erase r, A.p x * Real.exp (-|x - r| * |z.re|)) < A.p r)
    {t : ℝ} (ht : 0 ≤ t) : A.moment 0 (-(t : ℂ)) z ≠ 0 := by
  let E := Real.exp (r * z.re + t * r^2 / 2)
  let f := A.tilt (-(t : ℂ)) z
  have hb (x : ℝ) (hx : x ∈ A.S) :
      ‖f x‖ ≤ A.p x * Real.exp (-|x - r| * |z.re|) * E := by
    unfold f E
    rw [A.tilt_norm_neg t z hx, mul_assoc, ← Real.exp_add, ← hz x hx]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (A.mass_pos x hx).le
    have hs : x^2 ≤ r^2 := sq_le_sq.mpr ((A.bound x hx).trans_eq hr'.symm)
    nlinarith [mul_le_mul_of_nonneg_left hs ht]
  have hlt : ‖∑ x ∈ A.S.erase r, f x‖ < ‖f r‖ := by
    calc
      _ ≤ ∑ x ∈ A.S.erase r, ‖f x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ A.S.erase r, A.p x * Real.exp (-|x - r| * |z.re|) * E :=
        Finset.sum_le_sum (fun x hx => hb x (Finset.mem_of_mem_erase hx))
      _ < A.p r * E := by
        rw [← Finset.sum_mul]
        exact mul_lt_mul_of_pos_right hsmall (Real.exp_pos _)
      _ = ‖f r‖ := (A.tilt_norm_neg t z hr).symm
  intro hzero
  have hneg : (∑ x ∈ A.S.erase r, f x) = -f r := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.sum_erase_add _ _ hr]
    simpa only [moment, pow_zero, mul_one] using hzero
  rw [hneg, norm_neg] at hlt
  exact lt_irrefl _ hlt

/-- Beyond a fixed vertical strip the extreme atom dominates uniformly in nonnegative time. -/
lemma outer : ∃ M : ℝ, ∀ z : ℂ, M < |z.re| → ∀ t : ℝ, 0 ≤ t →
    A.moment 0 (-(t : ℂ)) z ≠ 0 ∧ A.moment 0 (-(t : ℂ)) (-z) ≠ 0 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((A.tail_small A.right).and (A.tail_small A.left))
  have hn (z : ℂ) (hz : M < |z.re|) (t : ℝ) (ht : 0 ≤ t) :
      A.moment 0 (-(t : ℂ)) z ≠ 0 := by
    rcases le_total 0 z.re with h | h
    · refine A.endpoint_dominates A.right (abs_of_pos A.pos) ?_ (hM _ hz.le).1 ht
      intro x hx
      have hxr : x - A.R ≤ 0 := sub_nonpos.mpr (abs_le.mp (A.bound x hx)).2
      rw [abs_of_nonpos hxr, neg_neg, abs_of_nonneg h]
    · refine A.endpoint_dominates A.left (by rw [abs_neg, abs_of_pos A.pos]) ?_ (hM _ hz.le).2 ht
      intro x hx
      have hxr : 0 ≤ x - -A.R := sub_nonneg.mpr (abs_le.mp (A.bound x hx)).1
      rw [abs_of_nonneg hxr, abs_of_nonpos h, neg_mul_neg]
  exact ⟨M, fun z hz t ht => ⟨hn z hz t ht, hn (-z) (by simpa using hz) t ht⟩⟩

end Model

end Low

end MMSE
