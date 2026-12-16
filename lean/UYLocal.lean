import UYSetup

/-! # Localized analytic functions and their coefficient bounds -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Spectral

open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
variable {G a χ : ℂ → ℂ}

lemma cost_near (hL : 1000000 ≤ L) (h : |ω-j| ≤ 200000) :
    cost j ≤ cost ω * Real.exp (L/100) := by
  have hu : |j| ≤ |ω| + 200000 := by
    rw [abs_sub_comm] at h
    have hs := abs_add_le ω (j-ω)
    rw [add_sub_cancel] at hs
    linarith
  have hr : √(π*|j|) ≤ √(π*|ω|)+1000 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le,Real.pi_lt_four,
      Real.sq_sqrt (show 0 ≤ π*|ω| by positivity),Real.sqrt_nonneg (π*|ω|)]
  rw [cost,cost,← Real.exp_add,Real.exp_le_exp]
  linarith

lemma cost_center (hL : 0 ≤ L) (hj : |j| ≤ 61000*L^2) :
    cost j ≤ Real.exp (1000*L) := by
  rw [cost,Real.exp_le_exp]
  linarith [Pattern.radius_cap hL hj]

lemma global_coefficient (h : Band p H L) (hw : Window L j χ)
    (ha : p.LocalInverse H L j N a) {z : ℂ} (hr : |z.re-j| ≤ 200000)
    (hi : |z.im| ≤ 100000) :
    ‖a z‖ ≤ Real.exp (1001*L) := by
  refine (ha.bound z hr hi).trans ((mul_le_mul_of_nonneg_right
    (cost_center h.pos.le hw.center) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [h.pos]


lemma localized_real (h : Band p H L) (hg : Target L G) (hw : Window L j χ)
    (ha : p.LocalInverse H L j N a) (hr : |ω-j| ≤ 200000) :
    ‖localized χ G a ω‖ ≤ Real.exp (-(97/100)*L) := by
  have hb := (ha.bound ω hr (by simp)).trans
    (mul_le_mul_of_nonneg_right (cost_near h.large hr) (Real.exp_pos _).le)
  rw [localized,norm_mul,norm_mul]
  calc
    _ ≤ ‖G ω‖ * (cost ω * Real.exp (L/100) * Real.exp (L/100)) :=
      mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hw.real ω)) hb (norm_nonneg _)
        (norm_nonneg _)
    _ = cost ω * ‖G ω‖ * (Real.exp (L/100) * Real.exp (L/100)) := by ring
    _ ≤ Real.exp (-L) * (Real.exp (L/100) * Real.exp (L/100)) :=
      mul_le_mul_of_nonneg_right (hg.real ω) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith [h.pos]

theorem local_hyp (h : Band p H L) (hg : Target L G) (hw : Window L j χ)
    (ha : p.LocalInverse H L j N a) :
    LocalHyp L j (localized χ G a) := by
  refine ⟨hw.center, fun z hr hi => ?_, fun z hr hi => ?_, fun z hr hi he => ?_,
    fun _ hr => localized_real h hg hw ha hr⟩
  · exact ((hw.analytic z).mul (hg.strip z hi).1).mul (ha.analytic z hr hi)
  · rw [localized,norm_mul,norm_mul]
    refine (mul_le_mul (mul_le_mul (hw.rect z hi) (hg.strip z hi).2 (norm_nonneg _)
      (by positivity)) (global_coefficient h hw ha hr hi) (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]
  · rw [localized,norm_mul,norm_mul]
    refine (mul_le_mul (mul_le_mul (hw.edge z hi he) (hg.strip z hi).2 (norm_nonneg _)
      (by positivity)) (global_coefficient h hw ha hr hi) (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]

end Spectral

end Inverse

end MMSE
