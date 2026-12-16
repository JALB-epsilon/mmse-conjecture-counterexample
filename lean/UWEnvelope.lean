import UFConversion
import UECancel
import UDReal

/-! # A weighted strip estimate for the difference of a prepared pair -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.Prepared

variable {P Q : Cloud} {L x : ℝ} {z : ℂ}

def residual (P Q : Cloud) (s : ℂ) := P.B s - Q.B s

lemma residual_spec (P Q : Cloud) (ω : ℝ) :
    trans (residual P Q) ω = spec (P.profile-Q.profile) ω := by
  simp only [trans,residual,spec,Cloud.B_exp,Pi.sub_apply,Complex.ofReal_sub]

private lemma polynomial (c : ℝ) :
    ∀ᶠ L : ℝ in atTop, 4*c*(5*L)^4 ≤ Real.exp (5*L) := by
  filter_upwards [const_exp_bound (4*c*5^4) one_pos,eventually_ge_atTop (0:ℝ)] with L hc hL
  rw [one_mul] at hc
  have he : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ = 4*c*5^4 * L^4 := by ring
    _ ≤ Real.exp L * (Real.exp L)^4 := mul_le_mul hc
      (pow_le_pow_left₀ hL he 4) (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; norm_num; ring_nf

private lemma low (h : Prepared 1000000 L P Q) (hL : 1 ≤ L)
    (hc : 4*Cloud.cancellationCost*(5*L)^4 ≤ Real.exp (5*L))
    (hs : Sector (5*L) (Complex.exp z)) (hx : z.re ≤ -2*L/3000) :
    Real.exp (100001*|z.re|) * ‖residual P Q (Complex.exp z)‖ ≤
      Real.exp (99*L) * Real.exp (-|z.re|) := by
  have hr : √‖Complex.exp z‖ * Real.exp (L/3000) = Real.exp (z.re/2 + L/3000) := by
    rw [Complex.norm_exp,← Real.exp_half,Real.exp_add]
  have hd : √‖Complex.exp z‖ * Real.exp (L/3000) ≤ 1 := by
    rw [hr,Real.exp_le_one_iff]; linarith
  have hv : P.variation Q ≤ 4 := by
    linarith [P.variation_le Q,h.left.total_le,h.right.total_le]
  have he := h.matched.cancellation hs h.left h.right hd
  rw [hr,← Real.exp_nat_mul] at he
  have hc' := Cloud.cancellationCost_pos
  have hm : ‖residual P Q (Complex.exp z)‖ ≤
      Real.exp (5*L) * Real.exp (1000000*(z.re/2+L/3000)) := by
    refine he.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_)
    convert mul_le_mul_of_nonneg_right hc (Real.exp_nonneg (1000000*(z.re/2+L/3000))) using 1
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,abs_of_nonpos (by linarith : z.re ≤ 0)]
  linarith

private lemma suppress (x : ℝ) : 100002*x - Real.exp x / 128 ≤ 128 * 100002^2 := by
  rcases le_total x 0 with hx|hx
  · linarith [Real.exp_pos x]
  have he : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have hs : x^2/4 ≤ Real.exp x := by
    rw [show x^2/4 = x/2*(x/2) by ring]
    exact (mul_le_mul he he (by positivity) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add,add_halves])
  nlinarith [sq_nonneg (x-256*100002)]

private lemma high (h : Prepared 1000000 L P Q) (hL : 128*100002^2 ≤ L)
    (hc : 4*10^10*(5*L)^4 ≤ Real.exp (5*L))
    (hs : Sector (5*L) (Complex.exp z)) (hx : -2*L/3000 ≤ z.re) :
    Real.exp (100001*|z.re|) * ‖residual P Q (Complex.exp z)‖ ≤
      Real.exp (99*L) * Real.exp (-|z.re|) := by
  have he := (norm_sub_le _ _).trans (add_le_add
    (h.left.B_spacing hs (Real.exp_nonneg _) h.spaceP)
    (h.right.B_spacing hs (Real.exp_nonneg _) h.spaceQ))
  rw [← mul_add,Complex.norm_exp,sq,neg_mul,← Real.exp_add,← Real.exp_add,
    show z.re + (-L/3000 + -L/3000) = z.re-2*L/3000 by ring] at he
  have hv : P.total + Q.total ≤ 4 := by linarith [h.left.total_le,h.right.total_le]
  have hm : ‖residual P Q (Complex.exp z)‖ ≤
      Real.exp (5*L) * Real.exp (-Real.exp (z.re-2*L/3000)/128) := by
    refine he.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_)
    convert mul_le_mul_of_nonneg_right hc (Real.exp_nonneg
      (-Real.exp (z.re-2*L/3000)/128)) using 1
    ring
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rcases le_total z.re 0 with hy|hy
  · rw [abs_of_nonpos hy]
    linarith [Real.exp_pos (z.re-2*L/3000)]
  rw [abs_of_nonneg hy]
  linarith [suppress (z.re-2*L/3000)]

lemma envelope :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : Cloud, Prepared 1000000 L P Q →
      LogBound (5*L) 100001 (Real.exp (99*L)) (residual P Q) := by
  filter_upwards [eventually_ge_atTop (128*100002^2),polynomial Cloud.cancellationCost,
    polynomial (10^10)] with L hL hc hs P Q h
  have ha : 16 ≤ 5*L := by linarith
  refine ⟨ha,Real.exp_nonneg _,fun s h' =>
    (h.left.B_analytic h').sub (h.right.B_analytic h'),?_⟩
  intro z hz
  have ht := log_sector ha hz
  rcases le_total z.re (-2*L/3000) with hx|hx
  · exact h.low (by linarith) hc ht hx
  exact h.high hL hs ht hx

end MMSE.Inverse.Prepared
