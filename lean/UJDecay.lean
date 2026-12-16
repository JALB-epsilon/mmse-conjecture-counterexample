import UJLoss

/-! # Uniform bounds on the residue contour -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {z : ℂ} {N B d r : ℝ} {ζ : ℂ}

lemma Window.far_loss (h : Window B N ζ) (hf : Far N z)
    (hd : 0 ≤ d) (hi : (pole N z).im ≤ -(d*π)) :
    ‖res N ζ z‖ ≤ 16 * Real.exp (slack B + 1 + (N+z.re)/1000 -
      (49/100*d*N^2 + 24/100*z.re^2)/(N+z.re)) := by
  have hp := cpow_bound (x:=N+z.re) h.band hf.norm_bound.1
    (hf.norm_bound.2.trans (by linarith [hf.large,hf.pos]))
  rw [res,norm_mul,norm_mul,norm_pow,Complex.norm_exp,neg_div,Complex.neg_re]
  have hs : ‖Complex.tanh z‖ ^ 2 ≤ 16 := by nlinarith [hf.tanh_bound,norm_nonneg (Complex.tanh z)]
  rw [mul_comm (16:ℝ)]
  refine mul_le_mul ?_ hs (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,add_div (49/100*d*N^2)]
  linarith [h.far_angle hf hd hi,hf.gaussian]

def rayCost (B : ℝ) := 16 * Real.exp (slack B + 1)

lemma rayCost_pos (B : ℝ) : 0 < rayCost B := by unfold rayCost; positivity

private lemma base_cost (hN : 0 < N) (hr : 0 < r) :
    (N+r)/1000 - (49/100*1*N^2 + 24/100*r^2)/(N+r) ≤ -(1/100)*r := by
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (N-r)]

private lemma deep_cost (hN : 0 < N) (hr : 0 < r) :
    (N+r)/1000 - (49/100*6*N^2 + 24/100*r^2)/(N+r) ≤ -(11/10)*N + -(1/100)*r := by
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (3*N-r),mul_pos hN hr]

lemma Window.far_bound (h : Window B N ζ) (hf : Far N z) :
    ‖res N ζ z‖ ≤ rayCost B * Real.exp (-(1/100)*z.re) := by
  refine (h.far_loss hf (by norm_num : (0:ℝ) ≤ 1)
    (by rw [one_mul]; exact hf.im_bound.2)).trans ?_
  rw [rayCost,mul_assoc (16:ℝ),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith [base_cost h.pos hf.pos])

lemma Window.deep_bound (h : Window B N ζ) (hr : span ≤ r) :
    ‖res N ζ (line r (-span))‖ ≤
      rayCost B * Real.exp (-(11/10)*N) * Real.exp (-(1/100)*r) := by
  have hf : Far N (line r (-span)) :=
    ⟨h.large,by rwa [line_re],by rw [line_im]; exact ⟨le_rfl,neg_nonpos.mpr span_pos.le⟩⟩
  refine (h.far_loss hf (by norm_num : (0:ℝ) ≤ 6)
    (pole_bottom_im N r).le).trans ?_
  rw [line_re,rayCost,mul_assoc (16:ℝ),mul_assoc (16:ℝ),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith [deep_cost h.pos (span_pos.trans_le hr)])

end MMSE.Inverse.Mellin
