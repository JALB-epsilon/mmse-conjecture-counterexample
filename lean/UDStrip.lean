import UDMean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Uniform angular estimate for complex Gaussian mixtures -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {P Q : Cloud} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → Cloud}

namespace Angular

private lemma projection_angle (hA : 16 ≤ A)
    (hz : |x| ≤ π / (A + 9 * Real.log A) * ((A + 5 * Real.log A)/2)) :
    1 ≤ A * Real.cos x := by
  have h : 0 < A := by linarith
  have hl : 1 ≤ Real.log A :=
    (Real.le_log_iff_exp_le h).mpr (by linarith [Real.exp_one_lt_three])
  have hl' : 0 < Real.log A := by linarith
  have hgap : A * (A + 5 * Real.log A) ≤ (A-1) * (A + 9 * Real.log A) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hl)]
  have hz' : |x| ≤ π/2 - π/(2*A) := by
    refine hz.trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hgap Real.pi_pos.le]
  have hpi : 0 < π/(2*A) := by positivity
  have ha := Real.mul_le_sin (show 0 ≤ π/2 - |x| by linarith)
    (show π/2 - |x| ≤ π/2 by linarith [abs_nonneg x])
  rw [Real.sin_pi_div_two_sub, Real.cos_abs] at ha
  calc
    (1 : ℝ) = A * (2 / π * (π / (2*A))) := by field_simp
    _ ≤ A * (2 / π * (π/2 - |x|)) := by gcongr; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left ha h.le

private lemma excess_tail (hP : P.Controlled A) (hA : 16 ≤ A) :
    (A+1) * Real.exp (-(A + 5 * Real.log A)) * P.total ≤ Real.exp (-A) / 2 := by
  have h : 0 < A := by linarith
  have he : -(A + 5 * Real.log A) = -A - (↑(5 : ℕ) : ℝ) * Real.log A := by norm_num; ring
  have ht : (A+1) * P.total / A^5 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := pow_le_pow_right₀ (show 1 ≤ A by linarith) (by decide : 2 ≤ 5)
    nlinarith [mul_le_mul_of_nonneg_left hP.total_le (show 0 ≤ A+1 by linarith)]
  rw [he, Real.exp_sub, Real.exp_nat_mul, Real.exp_log h]
  calc
    _ = Real.exp (-A) * ((A+1)*P.total/A^5) := by ring
    _ ≤ Real.exp (-A) * (1/2) := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = _ := by ring

private lemma projection_re (s : ℂ) (θ y x : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) * ek s y x).re =
      gk s.re y x * Real.cos (θ - s.im*(y-x)^2/2) := by
  rw [ek, ← Complex.exp_add, Complex.exp_re, ← Complex.ofReal_sub, ← Complex.ofReal_pow]
  simp only [gk, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, neg_zero,
    mul_one, add_zero, zero_add, sub_eq_add_neg]

private def axis (A : ℝ) (s : ℂ) (y u : ℝ) :=
  s.im*(y-u)^2/2 + s.im/s.re * ((A+5*Real.log A)/2)

/-- Project onto a bisector determined by a nearest site. Each site outside
the central angular range is charged its exponentially small Gaussian tail. -/
private lemma project_one (hA : 16 ≤ A) (hp : 0 < s.re)
    (hang : |s.im| ≤ π / (A + 9 * Real.log A) * s.re) (hnear : |y-u| ≤ |y-x|) :
    gk s.re y x ≤ A * (Complex.exp ((axis A s y u : ℂ) * Complex.I) * ek s y x).re +
      (A+1) * Real.exp (-(A + 5*Real.log A)) * gk s.re y u := by
  rw [projection_re]
  let t := s.re*(y-x)^2/2 - s.re*(y-u)^2/2
  let L := A + 5 * Real.log A
  have ha : 0 < A := by linarith
  have hl : 0 < Real.log A := Real.log_pos (by linarith)
  have ht : 0 ≤ t := by
    have hsq : (y-u)^2 ≤ (y-x)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hnear 2
    exact sub_nonneg.mpr (by gcongr)
  have hg := gk_pos s.re y x
  have hu := gk_pos s.re y u
  rcases le_total t L with h|h
  · have he : axis A s y u - s.im*(y-x)^2/2 = s.im/s.re * (L/2 - t) := by
      unfold axis L t
      field_simp
      ring
    rw [he]
    have hphase : |s.im / s.re * (L/2-t)| ≤ π / (A + 9*Real.log A) * (L/2) := by
      rw [abs_mul, abs_div, abs_of_pos hp]
      exact mul_le_mul ((div_le_iff₀ hp).mpr hang) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) (by positivity)
    have hc := projection_angle hA hphase
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_left_comm]
    exact le_mul_of_one_le_right hg.le hc
  · have hfar : gk s.re y x ≤ Real.exp (-L) * gk s.re y u := by
      rw [gk, gk, ← Real.exp_add, Real.exp_le_exp]
      unfold t at h
      linarith
    have hc : -(gk s.re y x) ≤ gk s.re y x * Real.cos (axis A s y u - s.im*(y-x)^2/2) := by
      simpa using mul_le_mul_of_nonneg_left
        (Real.neg_one_le_cos (axis A s y u - s.im*(y-x)^2/2)) hg.le
    rw [mul_assoc (A+1)]
    exact le_trans (by linarith :
      gk s.re y x ≤ A * (-gk s.re y x) + (A+1) * gk s.re y x)
      (add_le_add (mul_le_mul_of_nonneg_left hc ha.le)
        (mul_le_mul_of_nonneg_left hfar (by positivity)))

private lemma guard (hP : P.Controlled A) (hA : 16 ≤ A) (hp : 0 < s.re)
    (hang : |s.im| ≤ π / (A + 9*Real.log A) * s.re) :
    P.Guarded (2*A) s := by
  intro y
  obtain ⟨u, hu, hn⟩ := P.exists_nearest y
  have ha : 0 < A := by linarith
  have hu' : Real.exp (-A) * gk s.re y u ≤ P.Dpos s.re y :=
    (mul_le_mul_of_nonneg_right (hP.floor u hu) (gk_pos _ _ _).le).trans
      (Finset.single_le_sum (f := fun x => P.w x * gk s.re y x)
        (fun x hx => mul_nonneg (P.pos x hx).le (gk_pos _ _ _).le) hu)
  let r := Complex.exp ((axis A s y u : ℂ) * Complex.I)
  let C := (A+1) * Real.exp (-(A + 5*Real.log A))
  have hproj : P.Dpos s.re y ≤ A*‖P.D s y‖ + P.Dpos s.re y/2 := by
    calc
      _ ≤ ∑ x ∈ P.S, (A * (r * ((P.w x : ℂ) * ek s y x)).re +
          C * P.w x * gk s.re y u) := by
        apply Finset.sum_le_sum
        intro x hx
        have h := mul_le_mul_of_nonneg_left (project_one hA hp hang (hn x hx))
          (P.pos x hx).le
        rw [mul_left_comm r, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine h.trans_eq ?_
        unfold r C
        ring
      _ = A * (r * P.D s y).re + C * P.total * gk s.re y u := by
        rw [Finset.sum_add_distrib, Cloud.D, Cloud.total, Finset.mul_sum,
          Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
        apply add_le_add
        · refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans_eq ?_) ha.le
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        · refine (mul_le_mul_of_nonneg_right (excess_tail hP hA) (gk_pos _ _ _).le).trans ?_
          linarith only [hu']
  linarith only [hproj]

end Angular

namespace Cloud.Controlled

/-- The guard persists on an open neighborhood of each point of the closed
sector. The margin between 10 and 9 allows the contour to include its edges. -/
lemma guarded_eventually (hP : P.Controlled A) (hs : Sector A s) :
    ∀ᶠ z in 𝓝 s, P.Guarded (2*A) z := by
  have ha := hs.A_pos
  have hl : 0 < Real.log A := Real.log_pos (by linarith [hs.large])
  have hang : |s.im| < π / (A + 9*Real.log A) * s.re :=
    hs.angle.trans_lt (mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)) hs.pos)
  have he : ∀ᶠ z in 𝓝 s, |z.im| < π / (A + 9*Real.log A) * z.re :=
    ContinuousAt.eventually_lt (f := fun z : ℂ => |z.im|)
      (g := fun z => π / (A + 9*Real.log A) * z.re) (by fun_prop) (by fun_prop) hang
  filter_upwards [he, Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs.pos)]
    with z hz hp
  exact Angular.guard hP hs.large hp hz.le

/-- Uniform lower bound on the complex denominator relative to its positive counterpart. -/
lemma guarded (hP : P.Controlled A) (hs : Sector A s) : P.Guarded (2*A) s :=
  (hP.guarded_eventually hs).self_of_nhds

lemma D_ne (hP : P.Controlled A) (hs : Sector A s) (y : ℝ) : P.D s y ≠ 0 :=
  (hP.guarded hs).D_ne y

lemma R_integrable (hP : P.Controlled A) (hs : Sector A s) : Integrable (P.R s) :=
  (hP.guarded hs).R_integrable hs.pos

lemma cross (hP : P.Controlled A) (hs : Sector A s) (y : ℝ) (z : ℂ) :
    P.R s y = ∑ u ∈ P.S, (P.w u : ℂ) *
      (ek s y u * ((u : ℂ) - P.m s y) * ((u : ℂ) - z)) :=
  (hP.guarded hs).cross y z

lemma m_bound (hP : P.Controlled A) (hs : Sector A s) (y : ℝ) (hu : u ∈ P.S) :
    √‖s‖ * ‖P.m s y - (y : ℂ)‖ ≤ 1000*A^2*(1 + √s.re * |y-u|) :=
  (hP.guarded hs).m_bound hP hs.large hs.pos hs.norm_le y hu

end Cloud.Controlled
end Inverse

end MMSE
