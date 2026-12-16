import UTTail

/-! # Summing Gaussian windows over a finite grid -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace GaussianWindow

variable {L b x y j t R : ℝ} {z : ℂ} {S : Set ℝ} {n : ℕ}

def center (n : ℕ) (i : Fin (2*n)) := (i.val:ℝ) - n

lemma center_le (n : ℕ) (i : Fin (2*n)) : |center n i| ≤ (n:ℝ) := by
  have hi : (i.val:ℝ) < 2*(n:ℝ) := by exact_mod_cast i.isLt
  unfold center
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith⟩

lemma grid_integral (n : ℕ) (b : ℝ) (z : ℂ) :
    (∑ i : Fin (2*n), cell b (center n i) z) =
      ∫ t in Ioc (-(n:ℝ)) n, kernel b z t := by
  let a := fun i : ℕ => (i:ℝ)-n
  have ha (i : ℕ) : a (i+1) = a i + 1 := by unfold a; push_cast; ring
  have hs := intervalIntegral.sum_integral_adjacent_intervals (n:=2*n)
    (f:=kernel b z) (μ:=volume) (a:=a)
    (fun _ _ => (kernel_continuous b z).intervalIntegrable _ _)
  rw [show a 0 = -(n:ℝ) by simp [a],show a (2*n) = (n:ℝ) by unfold a; push_cast; ring,
    intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) n])] at hs
  simp_rw [ha] at hs
  exact (Fin.sum_univ_eq_sum_range (fun i => cell b (a i) z) (2*n)).trans hs

lemma grid_real (n : ℕ) (b x : ℝ) :
    (∑ i : Fin (2*n), cell b (center n i) x) =
      ((∫ t in Ioc (-(n:ℝ)) n, density b x t : ℝ) : ℂ) := by
  rw [grid_integral]
  simp_rw [kernel_real]
  exact integral_ofReal


lemma grid_norm (hb : 0 < b) (n : ℕ) (x : ℝ) :
    ‖∑ i : Fin (2*n), cell b (center n i) x‖ ≤ 1 := by
  rw [grid_real,Complex.norm_real,Real.norm_of_nonneg
    (setIntegral_nonneg measurableSet_Ioc (fun _ _ => density_nonneg _ _ _))]
  exact density_subprob hb x _

lemma grid_coverage (hL : 3 ≤ L) (hn : 60000*L^2 ≤ (n:ℝ)) (hx : |x| ≤ 30000*L^2) :
    ‖1 - ∑ i : Fin (2*n), cell (precision L) (center n i) x‖ ≤ Real.exp (-3000*L) := by
  have hb := precision_pos (show 0 < L by linarith)
  rw [grid_real,← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (density_subprob hb x _))]
  exact central_coverage hL hn hx

end GaussianWindow

end Inverse

end MMSE
