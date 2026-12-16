import MDelta

/-! # Exponential control of the integrated endpoint difference -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C h q p : ℝ} {e f : ℝ × ℝ}

def increment (S : Finset ℝ) (w : ℝ → ℝ) (l r s : ℝ) :=
  blockMM (insert l (insert r S)) w s + blockMM S w s -
    (blockMM (insert l S) w s + blockMM (insert r S) w s)

lemma midpoint (hs : 0 ≤ s) (l r y : ℝ) :
    K s l y*K s r y = (Real.exp (-s*rate (r-l))*K s ((l+r)/2) y)^2 := by
  rw [K_eq,K_eq,K_eq,mul_mul_mul_comm,←Real.exp_add, mul_left_comm (Real.exp _),
    mul_pow,←pow_two,←Real.exp_add,←Real.exp_nat_mul]
  congr 2
  unfold rate
  push_cast
  linear_combination -((r-l)^2/4)*(Real.sq_sqrt hs)

lemma midpoint_bound (hp : 0 < w l) (hq : 0 < w r) (hs : 0 ≤ s) (y : ℝ) :
    min (scores w s y l) (scores w s y r) ≤
      √(w l*w r)*Real.exp (-s*rate (r-l))*K s ((l+r)/2) y := by
  have h0 := K_pos s ((l+r)/2) y
  have hh : 0 ≤ √(w l*w r)*Real.exp (-s*rate (r-l))*K s ((l+r)/2) y := by positivity
  have he : (√(w l*w r)*Real.exp (-s*rate (r-l))*K s ((l+r)/2) y)^2 =
      scores w s y l*scores w s y r := by
    rw [mul_assoc,mul_pow,Real.sq_sqrt (by positivity),←midpoint hs]
    unfold scores
    ring
  have h1 : 0 < scores w s y l := mul_pos hp (K_pos _ _ _)
  have h2 : 0 < scores w s y r := mul_pos hq (K_pos _ _ _)
  rcases le_total (scores w s y l) (scores w s y r) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left h h1.le]
  rw [min_eq_right h]
  nlinarith [mul_le_mul_of_nonneg_right h h2.le]

namespace Inside
variable (H : Inside S w l r)
include H
lemma scored (s y : ℝ) : Inside S (scores w s y) l r :=
  ⟨mul_pos H.hp (K_pos _ _ _),mul_pos H.hq (K_pos _ _ _),
    scores_pos H.hw s y,H.h,H.hl,H.hr⟩

lemma diff_integrable (s : ℝ) : Integrable (fun y => diff S (scores w s y) l r) :=
  ((block_int H.both s).add (block_int H.hw s)).sub
    ((block_int H.front s).add (block_int H.back s))

lemma diff_integral (s : ℝ) : (∫ y, diff S (scores w s y) l r) = increment S w l r s := by
  have ha := block_int H.both s
  have hb := block_int H.hw s
  have hc := block_int H.front s
  have hd := block_int H.back s
  exact (integral_sub (ha.add hb) (hc.add hd)).trans
    (congrArg₂ (·-·) (integral_add ha hb) (integral_add hc hd))

lemma strict (s : ℝ) : 0 < increment S w l r s := by
  rw [←H.diff_integral,integral_pos_iff_support_of_nonneg (fun y => (H.scored s y).pos.le)
    (H.diff_integrable s)]
  rw [show Function.support (fun y => diff S (scores w s y) l r) = univ from
    eq_univ_of_forall fun y => (H.scored s y).pos.ne']
  exact isOpen_univ.measure_pos (μ:=volume) univ_nonempty

lemma upper (hs : 0 ≤ s) :
    increment S w l r s ≤ ((r-l)^2*√(w l*w r))*Real.exp (-s*rate (r-l)) := by
  let c := ((r-l)^2*√(w l*w r))*Real.exp (-s*rate (r-l))
  rw [←H.diff_integral]
  refine (integral_mono (H.diff_integrable s) ((K_int s ((l+r)/2)).const_mul c)
    (fun y => ?_)).trans_eq ?_
  · have h := (H.scored s y).bounded
    exact h.trans ((mul_le_mul_of_nonneg_right (midpoint_bound H.hp H.hq hs y)
      (sq_nonneg (r-l))).trans_eq (by unfold c;ring))
  rw [integral_const_mul,K_integral,mul_one]
end Inside


end MMSE
