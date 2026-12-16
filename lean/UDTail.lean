import UDStrip
import UDReal

/-! # Uniform Gaussian tail bounds for complex profile terms -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {P Q : Cloud} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → Cloud}

namespace ProfileBound

def cost (A : ℝ) (s : ℂ) (d : ℝ) : ℝ :=
  5*10^9 * A^4 * Real.exp (-‖s‖ * d^2 / 128)

def scale (A : ℝ) (s : ℂ) (y u : ℝ) : ℝ := 1000*A^2*(1 + √s.re * |y-u|)

lemma cost_nonneg (A : ℝ) (s : ℂ) (d : ℝ) : 0 ≤ cost A s d := by
  unfold cost
  positivity

lemma scale_nonneg (A : ℝ) (s : ℂ) (y u : ℝ) : 0 ≤ scale A s y u := by
  unfold scale
  positivity

lemma site (hs : Sector A s) (h : |y-v| ≤ |y-u|) :
    √‖s‖ * ‖(v : ℂ) - y‖ ≤ scale A s y u := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  calc
    _ ≤ 2*√s.re * |y-u| :=
      mul_le_mul hs.sqrt_norm_le h (abs_nonneg _) (by positivity)
    _ ≤ scale A s y u := by
      rw [scale, mul_assoc, mul_add, mul_one]
      have ha : 2 ≤ 1000*A^2 := by nlinarith [hs.large]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right ha (by positivity))

lemma mean (hP : P.Controlled A) (hs : Sector A s) (hv : v ∈ P.S)
    (h : |y-v| ≤ |y-u|) : √‖s‖ * ‖P.m s y - y‖ ≤ scale A s y u := by
  refine (hP.m_bound hs y hv).trans ?_
  unfold scale
  gcongr

lemma gap {a b : ℂ}
    (ha : √‖s‖ * ‖a - y‖ ≤ scale A s y u)
    (hb : √‖s‖ * ‖b - y‖ ≤ scale A s y u) :
    √‖s‖ * ‖a - b‖ ≤ 2 * scale A s y u := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub a y b)
    (Real.sqrt_nonneg _)).trans ?_
  rw [norm_sub_rev (y : ℂ) b, mul_add, two_mul]
  exact add_le_add ha hb

lemma far (h : |y-v| ≤ |y-u|) (hsep : d ≤ |u-v|) : d ≤ 2 * |y-u| := by
  have hh := abs_sub_le u y v
  rw [abs_sub_comm u y] at hh
  linarith

private lemma gaussian (hs : Sector A s) (hd : 0 ≤ d) (hfar : d ≤ 2 * |y-u|) :
    gk s.re y u * (1 + √s.re * |y-u|)^2 ≤
      16 * Real.exp (-‖s‖ * d^2 / 128) * gk (s.re/2) y u := by
  have ht : ‖s‖ * d^2 ≤ 8 * s.re * (y-u)^2 := by
    calc
      _ ≤ (2*s.re) * (2*|y-u|)^2 :=
        mul_le_mul hs.norm_le (pow_le_pow_left₀ hd hfar 2) (sq_nonneg _) (by linarith [hs.pos])
      _ = _ := by rw [mul_pow, sq_abs]; ring
  let r := √s.re * |y-u|
  have hr : r^2 = s.re * (y-u)^2 := by
    unfold r
    rw [mul_pow, Real.sq_sqrt hs.pos.le, sq_abs]
  have hb : (1+r)^2 ≤ 16 * Real.exp (r^2/8) := by
    nlinarith [sq_nonneg (r-1), Real.add_one_le_exp (r^2/8)]
  refine (mul_le_mul_of_nonneg_left hb (gk_pos _ _ _).le).trans ?_
  rw [gk, gk, mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  nlinarith [sq_nonneg r]

/-- A site term has an integrable Gaussian bound uniform in translations.
The second factor can also vanish identically at the chosen reference site. -/
lemma term (hs : Sector A s) (hd : 0 ≤ d) {a b : ℂ}
    (ha : √‖s‖ * ‖a‖ ≤ 2 * scale A s y u)
    (hb : √‖s‖ * ‖b‖ ≤ 2 * scale A s y u)
    (hfar : d ≤ 2 * |y-u| ∨ b = 0) (w : ℝ) :
    ‖s‖ * ‖(w : ℂ) * (ek s y u * a * b)‖ ≤
      cost A s d * (|w| * gk (s.re/2) y u) := by
  rcases hfar with hfar|rfl
  · rw [norm_mul, norm_mul, norm_mul, ek_norm, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = |w| * gk s.re y u * ((√‖s‖ * ‖a‖) * (√‖s‖ * ‖b‖)) := by
        calc
          _ = |w| * gk s.re y u * (‖s‖ * (‖a‖ * ‖b‖)) := by ring
          _ = _ := by
            conv_lhs => rw [← Real.mul_self_sqrt (norm_nonneg s)]
            ring
      _ ≤ |w| * gk s.re y u * ((2 * scale A s y u) * (2 * scale A s y u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul ha hb (by positivity) (by have := scale_nonneg A s y u; positivity))
          (by have := gk_pos s.re y u; positivity)
      _ = (4000000*A^4 * |w|) * (gk s.re y u * (1 + √s.re * |y-u|)^2) := by
        unfold scale
        ring
      _ ≤ (4000000*A^4 * |w|) *
          (16 * Real.exp (-‖s‖ * d^2 / 128) * gk (s.re/2) y u) :=
        mul_le_mul_of_nonneg_left (gaussian hs hd hfar) (by positivity)
      _ = 64000000 * A^4 * Real.exp (-‖s‖ * d^2 / 128) *
          (|w| * gk (s.re/2) y u) := by ring
      _ ≤ _ := by
        have := gk_pos (s.re/2) y u
        unfold cost
        gcongr
        norm_num
  · simp only [mul_zero, norm_zero]
    exact mul_nonneg (cost_nonneg _ _ _) (mul_nonneg (abs_nonneg _) (gk_pos _ _ _).le)


/-- Integration restores scale invariance. The Gaussian normalization cancels
against the square root in the profile prefactor. -/
lemma integrate {F : ℝ → ℂ} {T : Finset ℝ} {w : ℝ → ℝ} (hs : Sector A s)
    (hF : Integrable F) (hw : ∀ u ∈ T, 0 ≤ w u)
    (h : ∀ y, ‖s‖ * ‖F y‖ ≤ cost A s d * ∑ u ∈ T, w u * gk (s.re/2) y u) :
    ‖prefactor s * ∫ y, F y‖ ≤
      10^10 * A^4 * Real.exp (-‖s‖ * d^2/128) * ∑ u ∈ T, w u := by
  have hp := half_pos hs.pos
  have hi : ∀ u ∈ T, Integrable (fun y => w u * gk (s.re/2) y u) :=
    fun u _ => (gk_integrable hp u).const_mul _
  have hmain : ‖s‖ * ‖∫ y, F y‖ ≤
      cost A s d * ((∑ u ∈ T, w u) * (√(2*π) / √(s.re/2))) := by
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) (norm_nonneg s)).trans ?_
    rw [← integral_const_mul]
    refine (integral_mono (hF.norm.const_mul ‖s‖)
      ((integrable_finset_sum T hi).const_mul _) h).trans_eq ?_
    rw [integral_const_mul, integral_finset_sum T hi]
    simp_rw [integral_const_mul, gk_integral hp, Finset.sum_mul]
  have hrt : √‖s‖ / √(s.re/2) ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hp), Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hp.le, hs.norm_le]⟩
  rw [norm_mul, prefactor_norm]
  calc
    _ = (√‖s‖ / √(2*π)) * (‖s‖ * ‖∫ y, F y‖) := by ring
    _ ≤ (√‖s‖ / √(2*π)) *
        (cost A s d * ((∑ u ∈ T, w u) * (√(2*π) / √(s.re/2)))) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (√‖s‖ / √(s.re/2)) * (cost A s d * ∑ u ∈ T, w u) := by
      field_simp
    _ ≤ 2 * (cost A s d * ∑ u ∈ T, w u) :=
      mul_le_mul_of_nonneg_right hrt (mul_nonneg (cost_nonneg _ _ _) (Finset.sum_nonneg hw))
    _ = _ := by unfold cost; ring

end ProfileBound

end Inverse

end MMSE
