import UCPacket
import UFConversion

/-! # Exponential margins for a central perturbation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern
variable {d C N L x : ℝ} {p : Pattern 1000000 d} {s : ℂ}

def room (N : ℝ) := N/10^12

lemma exp_room (D : ℝ) : ∀ᶠ N : ℝ in atTop, D*N ≤ Real.exp (room N) := by
  filter_upwards [log_small (show (0:ℝ) < 1/(2*10^12) by norm_num),
    const_exp_bound D (show (0:ℝ) < 1/(2*10^12) by norm_num),
    eventually_gt_atTop (0:ℝ)] with N h hd hn
  have hu := Real.exp_le_exp.mpr h
  rw [Real.exp_log hn] at hu
  exact (mul_le_mul hd hu hn.le (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add,room];ring_nf)

structure Enough (C d N : ℝ) : Prop where
  big : 10^30 ≤ N
  level : 16 ≤ C
  offset : C ≤ room N
  dist : 1 ≤ d
  extent : 1000000 * Real.log d ≤ room N
  lim : N+C ≤ Real.exp (room N)
  coefficient : d+2*(N+C)*d ≤ Real.exp (room N)
  cost : Cloud.cancellationCost ≤ Real.exp (room N)

lemma enough (hc : 16 ≤ C) (hd : 1 ≤ d) : ∀ᶠ N : ℝ in atTop, Enough C d N := by
  filter_upwards [eventually_ge_atTop (10^30:ℝ), eventually_ge_atTop (C*10^12),
    eventually_ge_atTop (1000000*Real.log d*10^12), exp_room 2, exp_room (5*d),
    const_exp_bound Cloud.cancellationCost (show (0:ℝ) < 1/10^12 by norm_num)]
      with N hn hC hD h1 h2 h3
  have he : N+C ≤ 2*N := by linarith
  refine ⟨hn,hc,by unfold room;linarith,hd,by unfold room;linarith,he.trans h1,?_,?_⟩
  · exact le_trans (by nlinarith) h2
  · rwa [room,div_eq_inv_mul,← one_div]

namespace Enough
variable (h : Enough C d N)
include h

lemma positive : 0 < N := by linarith [h.big]

lemma large : 16 ≤ N+C := by linarith [h.positive,h.level]

lemma room_large : 10^18 ≤ room N := by unfold room; linarith [h.big]

lemma c_le : C ≤ Real.exp (room N) :=
  h.offset.trans (by linarith [Real.add_one_le_exp (room N)])

lemma denominator : N+C+10*Real.log (N+C)+4 ≤ N+12*room N := by
  have hl : Real.log (N+C) ≤ room N :=
    (Real.log_le_iff_le_exp (by linarith [h.large] : 0 < N+C)).mpr h.lim
  linarith [h.room_large,h.offset]

end Enough

end Pattern

end Inverse

end MMSE
