import UTKernel

/-! # Gaussian localization on the complex frequency rectangles -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace GaussianWindow

variable {L b x y j t R : ℝ} {z : ℂ} {S : Set ℝ} {n : ℕ}

def precision (L : ℝ) := L / 2500000

lemma precision_pos (hL : 0 < L) : 0 < precision L := by unfold precision; positivity

lemma scale_le (hL : 1 ≤ L) : √(precision L) / √(2*π) ≤ Real.exp (100*L) := by
  have hd : 1 ≤ √(2*π) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  refine (div_le_self (Real.sqrt_nonneg _) hd).trans (le_trans (b:=L) ?_ ?_)
  · refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
    unfold precision
    nlinarith
  · linarith [Real.add_one_le_exp (100*L)]

lemma rect_le (hL : 1 ≤ L) (hi : |z.im| ≤ 100000) (j : ℝ) :
    ‖cell (precision L) j z‖ ≤ Real.exp (2100*L) := by
  have him : z.im^2 ≤ 100000^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  refine cell_norm_le fun t _ => ?_
  rw [kernel_norm]
  refine (mul_le_mul_of_nonneg_right (scale_le hL) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold precision
  have hu := mul_le_mul_of_nonneg_left
    (show z.im^2 - (t-z.re)^2 ≤ 100000^2 by linarith [sq_nonneg (t-z.re)])
    (show 0 ≤ L by linarith)
  linarith

lemma edge_le (hL : 1 ≤ L) (hi : |z.im| ≤ 100000) (hr : 199998 ≤ |z.re-j|) :
    ‖cell (precision L) j z‖ ≤ Real.exp (-5800*L) := by
  have him : z.im^2 ≤ 100000^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  refine cell_norm_le fun t ht => ?_
  have ht' : |t-j| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have htr : 199997 ≤ |t-z.re| := by
    have hu := abs_sub_le z.re t j
    rw [abs_sub_comm z.re t] at hu
    linarith
  have hr' : 199997^2 ≤ (t-z.re)^2 := by
    rw [← sq_abs (t-z.re)]
    exact pow_le_pow_left₀ (by norm_num) htr 2
  rw [kernel_norm]
  refine (mul_le_mul_of_nonneg_right (scale_le hL) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold precision
  have hu := mul_le_mul_of_nonneg_left
    (show z.im^2 - (t-z.re)^2 ≤ 100000^2 - 199997^2 by linarith)
    (show 0 ≤ L by linarith)
  linarith

theorem cell_window (hL : 1 ≤ L) (hj : |j| ≤ 61000*L^2) :
    Window L j (cell (precision L) j) :=
  ⟨hj, cell_analytic (precision_pos (by linarith)) j,
    cell_real (precision_pos (by linarith)) j,fun _ hi => rect_le hL hi j,
    fun _ hi hr => edge_le hL hi hr⟩

end GaussianWindow

end Inverse

end MMSE
