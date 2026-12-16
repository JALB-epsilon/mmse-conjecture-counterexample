import UJDisk

/-! # Deformation to the finite steepest-descent segment -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {N B : ℝ} {ζ : ℂ}

def segment (N : ℝ) (ζ : ℂ) := direction * ∫ r in (0:ℝ)..span, res N ζ (diag r)

lemma diag_deriv (r : ℝ) : HasDerivAt diag direction r := by
  simpa only [one_mul,diag] using (ofReal_deriv r).mul_const direction

lemma path_integral {F G : ℂ → ℂ} (hF : ContinuousOn F disk)
    (hG : ∀ z ∈ disk, HasDerivAt G (F z) z) {a b : ℝ} (hab : a ≤ b)
    {c : ℂ} {γ : ℝ → ℂ} (hγ : ∀ r, HasDerivAt γ c r) (hm : MapsTo γ (Icc a b) disk) :
    c * (∫ r in a..b, F (γ r)) = G (γ b) - G (γ a) := by
  erw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=G ∘ γ) ?_ ?_
  · rw [uIcc_of_le hab]
    intro r hr
    exact ((hG _ (hm hr)).comp r (hγ r)).congr_deriv (mul_comm _ _)
  · apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hF.comp (fun r _ => (hγ r).continuousAt.continuousWithinAt) hm

lemma OnDisk.segment_eq (h : OnDisk N) (ζ : ℂ) :
    segment N ζ = (∫ r in (0:ℝ)..span, res N ζ r) - up (res N ζ) span span := by
  have hf := h.diff ζ
  obtain ⟨G,hG⟩ := hf.isExactOn_ball
  have hd := path_integral hf.continuousOn hG span_pos.le diag_deriv (fun _ => dia_mem)
  have ht := path_integral hf.continuousOn hG span_pos.le ofReal_deriv (fun _ => top_mem)
  have hv := path_integral hf.continuousOn hG (neg_nonpos.mpr span_pos.le)
    (line_deriv span) (fun _ => left_mem)
  rw [one_mul,Complex.ofReal_zero] at ht
  rw [line_zero] at hv
  rw [segment,up,hd,ht,hv,diag_zero,diag_line]
  ring

lemma Window.res_deform (h : Window B N ζ) (hd : OnDisk N) :
    (∫ z, rawRes N ζ z) = 2 * (segment N ζ + lowerRay (res N ζ) span span) := by
  rw [h.rawRes_split,hd.segment_eq,← h.res_shift,upper]
  ring

def errorCost (B : ℝ) := shiftCost B + ‖(8:ℂ)*π*I‖ * (100*rayCost B)

theorem Window.tail_segment (h : Window B N ζ) (hd : OnDisk N) :
    ‖tail N ζ (logistic N) - 8 * π * I * segment N ζ‖ ≤
      errorCost B * Real.exp (-(106/100)*N) := by
  have he := h.tail_error h.rawRes_int
  rw [h.res_deform hd] at he
  have hb := h.res_bottom.2
  have hp : 0 < 100 * rayCost B := mul_pos (by norm_num) (rayCost_pos B)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show -(11/10)*N ≤ -(106/100)*N by linarith [h.pos])) hp.le)
  rw [show tail N ζ (logistic N) - 8*π*I*segment N ζ =
    (tail N ζ (logistic N) - 4*π*I*(2*(segment N ζ + lowerRay (res N ζ) span span))) +
      8*π*I*lowerRay (res N ζ) span span by ring]
  refine (norm_add_le _ _).trans ?_
  rw [errorCost,add_mul,mul_assoc ‖(8:ℂ)*π*I‖,norm_mul]
  exact add_le_add he (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))

end MMSE.Inverse.Mellin
