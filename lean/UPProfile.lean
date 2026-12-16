import UPScale
import UWDecay

/-! # An integrable majorant uniform over the frequency strip -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern
variable {d C N L x : ℝ} {p : Pattern 1000000 d} {s : ℂ}

variable (r : p.RegularAt C N) (h : Enough C d N)
include r h

lemma low_signal (hs : Sector (N+C) s) (ht : ‖s‖ = Real.exp x)
    (hx : x ≤ -room N) :
    Real.exp (250001 * |x|) * ‖p.complexDiff N s‖ ≤
      Real.exp (-N+N/200000) * Real.exp (-|x|) := by
  have hd := Real.log_nonneg h.dist
  have hd' : 0 < d := by linarith [h.dist]
  have hu : √‖s‖*d ≤ Real.exp (x/3) := by
    rw [ht,←Real.exp_half]
    calc
      _ = Real.exp (x/2 + Real.log d) := by rw [Real.exp_add,Real.exp_log hd']
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h.extent,h.room_large])
  have hx' : x ≤ 0 := by linarith [h.room_large]
  have hv := r.matched.cancellation hs r.left r.right_large
    (hu.trans (Real.exp_le_one_iff.mpr (by linarith)))
  have hcar := Cloud.cancellationCost_pos
  have htop := r.C_pos
  have hn := r.N_pos
  have hnn : 0 ≤ √‖s‖*d := by positivity
  have hr := (Real.exp_pos (room N)).le
  have h0 : ‖p.complexDiff N s‖ ≤
      Real.exp (room N) * Real.exp (room N)^4 * Real.exp (x/3)^1000000 *
         (Real.exp (room N) * Real.exp (-N)) := by
    refine hv.trans ?_
    apply mul_le_mul _ (r.diff.trans (mul_le_mul_of_nonneg_right h.c_le (Real.exp_pos _).le))
      (Cloud.variation_nonneg _ _) (by positivity)
    gcongr
    · exact h.cost
    · exact h.lim
  apply (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans
  simp only [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,abs_of_nonpos hx']
  push_cast
  unfold room at *
  linarith only [hx,hx',hn]


lemma mid_signal (hs : Sector (N+C) s) (ht : ‖s‖ = Real.exp x)
    (hx : |x| ≤ room N) :
    Real.exp (250001 * |x|) * ‖p.complexDiff N s‖ ≤
      Real.exp (-N+N/200000) * Real.exp (-|x|) := by
  have hd : 0 ≤ d := by linarith [h.dist]
  have hv := (r.left.guarded hs).B_variation (r.right_large.guarded hs)
    hs.pos hs.norm_le hd r.left_bound r.right_bound
  have ht' := r.C_pos
  have hn := r.N_pos
  have he : 2 ≤ Real.exp (room N) := by linarith [Real.add_one_le_exp (room N),h.room_large]
  have h0 : ‖p.complexDiff N s‖ ≤
      Real.exp (room N) * Real.exp (room N) * Real.exp (room N)^2 *
         (Real.exp (room N) * Real.exp (-N)) := by
    rw [ht] at hv
    refine hv.trans ?_
    apply mul_le_mul _ (r.diff.trans (mul_le_mul_of_nonneg_right h.c_le (Real.exp_pos _).le))
      (Cloud.variation_nonneg _ _) (by positivity)
    gcongr
    · exact (le_abs_self x).trans hx
    · exact h.coefficient
  apply (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans
  simp only [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  push_cast
  unfold room at *
  linarith only [hx,hn]

lemma high_signal (hs : Sector (N+C) s) (ht : ‖s‖ = Real.exp x)
    (hx : room N ≤ x) :
    Real.exp (250001 * |x|) * ‖p.complexDiff N s‖ ≤
      Real.exp (-N+N/200000) * Real.exp (-|x|) := by
  have h0 : 10^18 ≤ x := h.room_large.trans hx
  have hx0 : 0 ≤ x := by linarith
  have hcost : (4:ℝ)*10^10 ≤ Real.exp (room N) := by
    linarith [Real.add_one_le_exp (room N), h.room_large]
  have hu := r.left.B_spacing hs zero_le_one r.spaceL
  have hv := r.right_large.B_spacing hs zero_le_one r.spaceR
  have hh : ‖p.complexDiff N s‖ ≤
      Real.exp (room N) * Real.exp (room N)^4 * Real.exp (-Real.exp x / 128) := by
    refine (norm_sub_le _ _).trans ((add_le_add hu hv).trans ?_)
    rw [ht,one_pow,mul_one,←mul_add]
    have ht' : (p.left N).total + (p.right N).total ≤ 4 :=
      by linarith [r.left.total_le,r.right.total_le]
    refine (mul_le_mul_of_nonneg_left ht' (by positivity)).trans ?_
    rw [mul_comm _ (4:ℝ),←mul_assoc,←mul_assoc]
    have ha : 0 ≤ N+C := by linarith [h.large]
    gcongr
    exact h.lim
  apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
  simp only [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,abs_of_nonneg hx0]
  push_cast
  have hq : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have he := pow_le_pow_left₀ (by positivity) hq 2
  rw [sq (Real.exp _),←Real.exp_add,add_halves] at he
  unfold room at *
  nlinarith only [he,hx,mul_le_mul_of_nonneg_right h0 hx0,hx0]


theorem raw_bound : LogBound (N+C) 250001 (Real.exp (-N+N/200000)) (p.complexDiff N) := by
  refine ⟨h.large,(Real.exp_pos _).le,
    fun _ hs => (r.left.B_analytic hs).sub (r.right_large.B_analytic hs),?_⟩
  intro z hz
  have hs := log_sector h.large hz
  rcases le_total z.re (-room N) with hn|hn
  · exact low_signal r h hs (Complex.norm_exp z) hn
  rcases le_total z.re (room N) with ht|ht
  · exact mid_signal r h hs (Complex.norm_exp z) (abs_le.mpr ⟨hn,ht⟩)
  exact high_signal r h hs (Complex.norm_exp z) ht

lemma raw_small : Small (p.diff N) (Real.exp (N/50000)) := by
  have he (x : ℝ) : p.complexDiff N ↑(Real.exp x) = (p.diff N x : ℂ) := by
    simp only [complexDiff,Complex.ofReal_exp,diff,Cloud.B_exp,Complex.ofReal_sub]
  refine ((raw_bound r h).small (by norm_num) he).mono ?_
  have ht : 2 ≤ Real.exp (room N) := by linarith [h.room_large,Real.add_one_le_exp (room N)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have he' := h.denominator
  unfold room at *
  linarith only [he',r.N_pos]

omit r h in
lemma score_as_trans (p : Pattern 1000000 d) (N : ℝ) :
    p.score N = trans (p.complexDiff N) := by
  funext ζ
  simp only [trans,score,complexDiff,Cloud.B_exp,diff,Complex.ofReal_sub]

lemma raw_tail (hL : 1 ≤ L) (hN : N ≤ 500*L) (ω : ℝ) (hω : 4000000*L^2 ≤ |ω|) :
    cost ω * ‖p.score N ω‖ ≤ Real.exp (-4000*L) := by
  rw [score_as_trans]
  have hi : 2*Real.exp (-N+N/200000) ≤ Real.exp (0*L) := by
    have hu : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith [h.big]
  have hw : π/width (N+C) ≤ 520*L := by
    rw [pi_div_width]
    have ha := h.denominator
    unfold room at ha
    linarith
  refine ((raw_bound r h).far_decay (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hi hw hω).trans ?_
  rw [Real.exp_le_exp]
  linarith


end Pattern

end Inverse

end MMSE
