import UTGrid
import UTInverse

/-! # Finite Gaussian partition on the central frequency band -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

open GaussianWindow

/-- The real windows have total mass at most one and cover the central band up to
an exponentially small remainder. -/
theorem gaussian_partition :
    ∀ᶠ L : ℝ in atTop, ∃ n : ℕ, ∃ j : Fin n → ℝ, ∃ χ : Fin n → ℂ → ℂ,
      (n:ℝ) ≤ Real.exp (L/1000) ∧ (∀ i, Window L (j i) (χ i)) ∧
      (∀ ω : ℝ, ‖∑ i, χ i ω‖ ≤ 1) ∧
      ∀ ω : ℝ, |ω| ≤ 30000*L^2 → ‖1 - ∑ i, χ i ω‖ ≤ Real.exp (-3000*L) := by
  filter_upwards [eventually_ge_atTop (3:ℝ),Pattern.scaled_power_budget 2
    (by norm_num : (0:ℝ)<500) (by norm_num : (0:ℝ)<1000)] with L hL he
  let n := ⌈60000*L^2⌉₊
  have hl : 60000*L^2 ≤ (n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ) ≤ 61000*L^2 := by
    unfold n
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 60000*L^2 by positivity)]
  refine ⟨2*n,GaussianWindow.center n,fun i => cell (precision L) (GaussianWindow.center n i),?_,
    fun i => cell_window (by linarith) ((center_le n i).trans hu),
    grid_norm (precision_pos (by linarith)) n,fun _ hx => grid_coverage hL hl hx⟩
  push_cast
  exact (show (2:ℝ)*n ≤ (500*L)^2 by nlinarith [sq_nonneg L]).trans he

end Inverse

end MMSE
