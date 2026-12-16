import UDAnalytic
import UPRegular
import UMSetup
import UEVariation

/-! # Exact central insertion for a Gaussian cloud -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Cloud

/-- Add mass at the origin. The ordinary cloud may be unnormalized. -/
def addOrigin (P : Cloud) (hq : 0 < q) : Cloud where
  S := insert 0 P.S
  w u := P.w u + if u = 0 then q else 0
  nonempty := Finset.insert_nonempty _ _
  pos := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · simp only
      exact add_pos_of_nonneg_of_pos (P.weight_nonneg 0) hq
    exact add_pos_of_pos_of_nonneg (P.pos u hu) (by split <;> positivity)
  off := by
    intro u hu
    rw [Finset.mem_insert, not_or] at hu
    simp [P.off u hu.2, hu.1]

lemma addOrigin_sum (h0 : 0 ∉ P.S) (hq : 0 < q) (f : ℝ → ℂ) :
    (∑ u ∈ (P.addOrigin hq).S, ((P.addOrigin hq).w u : ℂ) * f u) =
      (q : ℂ) * f 0 + ∑ u ∈ P.S, (P.w u : ℂ) * f u := by
  simp only [addOrigin, Finset.sum_insert h0, P.off 0 h0, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have h : u ≠ 0 := by rintro rfl; exact h0 hu
  rw [if_neg h, add_zero]

lemma D_addOrigin (h0 : 0 ∉ P.S) (hq : 0 < q) (s : ℂ) (y : ℝ) :
    (P.addOrigin hq).D s y = (q : ℂ) * ek s y 0 + P.D s y :=
  addOrigin_sum h0 hq (ek s y)

lemma Dpos_addOrigin (h0 : 0 ∉ P.S) (hq : 0 < q) (S y : ℝ) :
    (P.addOrigin hq).Dpos S y = q * gk S y 0 + P.Dpos S y := by
  apply Complex.ofReal_injective
  rw [← D_real, D_addOrigin h0, ek_real, D_real]
  push_cast
  rfl

lemma N_addOrigin (h0 : 0 ∉ P.S) (hq : 0 < q) (s : ℂ) (y : ℝ) :
    (P.addOrigin hq).N s y = P.N s y := by
  simpa only [N, mul_assoc, Complex.ofReal_zero, mul_zero, zero_add] using
    addOrigin_sum h0 hq (fun u => ek s y u * u)

lemma support_addOrigin (hq : 0 < q) (hd : 0 ≤ d)
    (h : ∀ u ∈ P.S, |u| ≤ d) : ∀ u ∈ (P.addOrigin hq).S, |u| ≤ d := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · simpa
  exact h u hu

lemma R_addOrigin (h0 : 0 ∉ P.S) {hq : 0 < q} (hg : P.Guarded L s)
    (hg' : (P.addOrigin hq).Guarded L s) (y : ℝ) :
    (P.addOrigin hq).R s y - P.R s y =
      q * (ek s y 0 * P.m s y * (P.addOrigin hq).m s y) := by
  rw [hg'.cross y (P.m s y), addOrigin_sum h0 hq, hg.cross y ((P.addOrigin hq).m s y)]
  have he : (∑ u ∈ P.S, (P.w u : ℂ) * (ek s y u * ((u : ℂ) - (P.addOrigin hq).m s y) *
      ((u : ℂ) - P.m s y))) =
      ∑ u ∈ P.S, (P.w u : ℂ) * (ek s y u * ((u : ℂ) - P.m s y) *
      ((u : ℂ) - (P.addOrigin hq).m s y)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [he, add_sub_cancel_right, Complex.ofReal_zero]
  ring

lemma B_addOrigin (h0 : 0 ∉ P.S) {hq : 0 < q} (hg : P.Guarded L s)
    (hg' : (P.addOrigin hq).Guarded L s) (hp : 0 < s.re) :
    (P.addOrigin hq).B s - P.B s = prefactor s * q *
      ∫ y : ℝ, ek s y 0 * P.m s y * (P.addOrigin hq).m s y := by
  rw [B, B, ← mul_sub, ← integral_sub (hg'.R_integrable hp) (hg.R_integrable hp)]
  erw [mul_assoc (prefactor s), ← integral_const_mul (q : ℂ)]
  exact congrArg _ (integral_congr_ae (ae_of_all _ (R_addOrigin h0 hg hg')))

lemma Dpos_single (hu : u ∈ P.S) (S y : ℝ) : P.w u * gk S y u ≤ P.Dpos S y :=
  Finset.single_le_sum (f := fun x => P.w x * gk S y x)
    (fun x hx => mul_nonneg (P.pos x hx).le (gk_pos _ _ _).le) hu

/-- Quantitative stability of a nonzero denominator under adding a small atom. -/
lemma Guarded.addOrigin (hg : P.Guarded L s) (h0 : 0 ∉ P.S) (hq : 0 < q)
    (hL : 1 ≤ L)
    (hsmall : ∀ y, 2*L * (q * gk s.re y 0) ≤ P.Dpos s.re y) :
    (P.addOrigin hq).Guarded (2*L+1) s := by
  intro y
  rw [Dpos_addOrigin h0, D_addOrigin h0]
  have hL0 : 0 < L := by linarith
  have hq' : ‖(q : ℂ) * ek s y 0‖ = q * gk s.re y 0 := by
    rw [norm_mul, ek_norm, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have h := norm_sub_norm_le (P.D s y) (-((q : ℂ) * ek s y 0))
  rw [sub_neg_eq_add, norm_neg, add_comm, hq'] at h
  have hh := mul_le_mul_of_nonneg_left h hL0.le
  have hs : q * gk s.re y 0 ≤ ‖(q : ℂ) * ek s y 0 + P.D s y‖ := by
    rw [← mul_le_mul_iff_right₀ hL0]
    linarith only [hg y, hsmall y, hh]
  linarith only [hg y, hsmall y, hh, hs]

end Cloud

end Inverse

end MMSE
