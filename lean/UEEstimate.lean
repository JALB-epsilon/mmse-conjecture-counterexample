import UEGauss
import UDMean

/-! # Groupwise cancellation for fixed observation and its integrated bound -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.Cloud

variable {P Q : Cloud} {p q s : ℂ} {A a d y r : ℝ} {n : ℕ}
  {ι : Type*} {I : Finset ι} {H J : ι → Cloud}

namespace LocalEstimate

/-- A mixed quadratic risk with two possibly external posterior means. -/
private def mixed (P : Cloud) (s : ℂ) (y : ℝ) (p q : ℂ) : ℂ :=
  ∑ u ∈ P.S, (P.w u : ℂ) * (ek s y u * ((u:ℂ)-p) * ((u:ℂ)-q))

private lemma mixed_sum (h : P.Groups I H) (s : ℂ) (y : ℝ) (p q : ℂ) :
    mixed P s y p q = ∑ i ∈ I, mixed (H i) s y p q :=
  h.sum _

private lemma mixed_symm (P : Cloud) (s : ℂ) (y : ℝ) (p q : ℂ) :
    mixed P s y p q = mixed P s y q p :=
  Finset.sum_congr rfl fun _ _ => by ring

private lemma scaled_sum (P : Cloud) (s p q : ℂ) (a y : ℝ) (hr : 0 < r) :
    (∑ u ∈ P.S, (P.w u : ℂ) *
      test (s/(r:ℂ)^2) ((r:ℂ)*(p-a)) ((r:ℂ)*(q-a)) (r*(y-a)) ((r*(u-a):ℝ):ℂ)) =
      (r:ℂ)^2 * mixed P s y p q := by
  rw [mixed,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [test_atom s p q a y u hr,mul_left_comm]

private lemma single_estimate (hm : P.Matched Q a d n)
    (hA : 16 ≤ A) (hr : 0 < r) (he : r^2 = ‖s‖) (hs : ‖s‖ ≤ 2*s.re)
    (hp : ∀ u ∈ P.S, r * ‖p-(y:ℂ)‖ ≤ 1000*A^2*(1+√s.re*|y-u|))
    (hq : ∀ u ∈ Q.S, r * ‖q-(y:ℂ)‖ ≤ 1000*A^2*(1+√s.re*|y-u|))
    (hd : r*d ≤ 1) :
    ‖(r:ℂ)^2 * (mixed P s y p q - mixed Q s y p q)‖ ≤
       2 * diskCost * A^4 * (r*d)^n * P.variation Q * gk (r^2/8) y a := by
  have hr' : √s.re ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le,by rw [he]; exact s.re_le_norm⟩
  obtain ⟨hu,hu'⟩ := P.nonempty
  obtain ⟨hv,hv'⟩ := Q.nonempty
  have h₁ := rescaled_mean hr.le hr' hd (hm.left hu hu') (hp hu hu')
  have h₂ := rescaled_mean hr.le hr' hd (hm.right hv hv') (hq hv hv')
  obtain ⟨hz,hz'⟩ := rescaled_sector hr he hs
  have hc : 0 ≤ diskCost * A^4 * Real.exp (-(1/16)*(r*(y-a))^2) :=
    mul_nonneg (mul_nonneg diskCost_pos.le (by positivity)) (Real.exp_nonneg _)
  have ht := hm.analytic_bound hr.le hd (test_diff _ _ _ _) hc (test_le hA hz hz' h₁ h₂)
  rw [scaled_sum P _ _ _ _ _ hr,scaled_sum Q _ _ _ _ _ hr,← mul_sub] at ht
  refine ht.trans_eq ?_
  rw [gk,show -(r^2/8 * (y-a)^2 /2) = -(1/16)*(r*(y-a))^2 by ring]
  ring

private lemma pointwise (hA : 16 ≤ A) (hs : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re)
    (hP : P.Guarded (2*A) s) (hQ : Q.Guarded (2*A) s)
    (hp : P.Controlled A) (hq : Q.Controlled A)
    (h : P.Groups I H) (j : Q.Groups I J) {c : ι → ℝ}
    (hm : ∀ i ∈ I, (H i).Matched (J i) (c i) d n) (hd : √‖s‖*d ≤ 1)
    (hr : 0 < √‖s‖) (y : ℝ) :
    ‖(√‖s‖ : ℂ)^2 * (P.R s y - Q.R s y)‖ ≤
      ∑ i ∈ I, 2 * diskCost * A^4 * (√‖s‖*d)^n *
        (H i).variation (J i) * gk ((√‖s‖)^2/8) y (c i) := by
  have h₁ : P.R s y = mixed P s y (P.m s y) (Q.m s y) := hP.cross y _
  have h₂ : Q.R s y = mixed Q s y (P.m s y) (Q.m s y) :=
    (hQ.cross y _).trans (mixed_symm Q s y _ _)
  rw [h₁,h₂,mixed_sum h,mixed_sum j,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply norm_sum_le_of_le
  intro i hi
  exact single_estimate (hm i hi) hA hr (Real.sq_sqrt (norm_nonneg _)) hn
    (fun u hu => hP.m_bound hp hA hs hn y (h.mem hi hu))
    (fun u hu => hQ.m_bound hq hA hs hn y (j.mem hi hu)) hd

private lemma scaled_profile (hs : 0 < s.re)
    (hP : P.Guarded (2*A) s) (hQ : Q.Guarded (2*A) s) :
    ‖P.B s - Q.B s‖ =
      √‖s‖ / √(2*π) * ‖∫ y, (√‖s‖:ℂ)^2 * (P.R s y - Q.R s y)‖ := by
  rw [B,B,← mul_sub,← integral_sub (hP.R_integrable hs) (hQ.R_integrable hs)]
  erw [integral_const_mul ((√‖s‖:ℂ)^2) (fun y : ℝ => P.R s y - Q.R s y)]
  rw [norm_mul,prefactor_norm,norm_mul,norm_pow,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (norm_nonneg _)]
  ring_nf
  rfl

private lemma integral_estimate (hr : 0 < r) (b : ι → ℝ) (c : ι → ℝ)
    {F : ℝ → ℂ} (hb : ∀ i ∈ I, 0 ≤ b i)
    (h : ∀ y, ‖F y‖ ≤ ∑ i ∈ I, b i * gk (r^2/8) y (c i)) :
    r / √(2*π) * ‖∫ y, F y‖ ≤ 3 * ∑ i ∈ I, b i := by
  have hr' : 0 < r^2/8 := by positivity
  have hi (i : ι) (_ : i ∈ I) : Integrable (fun y => b i * gk (r^2/8) y (c i)) :=
    (gk_integrable hr' (c i)).const_mul _
  have ht := norm_integral_le_of_norm_le (integrable_finset_sum I hi) (ae_of_all _ h)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ r / √(2*π))).trans ?_
  rw [integral_finset_sum I hi,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi' => ?_
  rw [integral_const_mul,gk_integral hr',Real.sqrt_div (sq_nonneg r),Real.sqrt_sq hr.le]
  calc
    _ = √8 * b i := by field_simp
    _ ≤ 3 * b i := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (hb i hi')

end LocalEstimate

open LocalEstimate

/-- Absolute constant in the local moment matching bound. -/
def cancellationCost : ℝ := 6 * diskCost

lemma cancellationCost_pos : 0 < cancellationCost :=
  mul_pos (by norm_num) diskCost_pos

/-- Local moment cancellation with a denominator bound, uniform in the number of groups. -/
theorem Guarded.cancellation (hP : P.Guarded (2*A) s) (hQ : Q.Guarded (2*A) s)
    (hA : 16 ≤ A) (hs : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re)
    (hp : P.Controlled A) (hq : Q.Controlled A)
    (h : P.Groups I H) (j : Q.Groups I J) {c : ι → ℝ}
    (hm : ∀ i ∈ I, (H i).Matched (J i) (c i) d n) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤
      cancellationCost * A^4 * (√‖s‖*d)^n * ∑ i ∈ I, (H i).variation (J i) := by
  have hr := Real.sqrt_pos.mpr (hs.trans_le s.re_le_norm)
  have hb (i : ι) (hi : i ∈ I) :
      0 ≤ 2 * diskCost * A^4 * (√‖s‖*d)^n * (H i).variation (J i) := by
    have hd' := (hm i hi).d_nonneg
    have hc := diskCost_pos
    exact mul_nonneg (by positivity) (variation_nonneg _ _)
  rw [scaled_profile hs hP hQ]
  refine (integral_estimate hr _ _ hb (pointwise hA hs hn hP hQ hp hq h j hm hd hr)).trans_eq ?_
  rw [← Finset.mul_sum,cancellationCost]
  ring

end MMSE.Inverse.Cloud
