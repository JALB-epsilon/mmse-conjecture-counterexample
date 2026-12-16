import UMResidue

/-! # Horizontal Mellin shift with an exponentially small error -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {B N : ℝ} {ζ : ℂ}

lemma kernel_top_int (hN : 10000 ≤ N) (ζ : ℂ) (z : ℝ) :
    IntegrableOn (fun x : ℝ => kernel N ζ z x) (Ioi (start N)) := by
  have ha : 0 < start N := by linarith [start_large hN]
  refine (ray_int (C:=Real.exp (overhead N ζ) * Real.exp (-(1/100)*|z|))
    ha.le (by norm_num : -(1/100:ℝ) < 0) (by positivity) ?_ ?_).1
  · exact fun x hx => (kernel_cont Complex.continuous_ofReal.continuousAt
      (continuousAt_const (y:=z)) (by rw [Complex.ofReal_re]; exact ha.trans hx)
      (real_den_ne _ _) ζ).continuousWithinAt
  · intro x hx
    exact (real_bound hN hx ζ z).trans_eq (by ring)

lemma Window.kernel_bottom (h : Window B N ζ) (z : ℝ) :
    IntegrableOn (fun x : ℝ => kernel N ζ z (line x (-height))) (Ioi (start N)) ∧
    ‖lowerRay (kernel N ζ z) (start N) height‖ ≤
      1000 * Real.exp (slack B - (106/100)*N) * Real.exp (-(1/1000)*|z|) := by
  have ha : 0 < start N := by linarith [start_large h.large]
  have hc : ContinuousOn (fun x => kernel N ζ z (line x (-height))) (Ioi (start N)) := by
    intro x hx
    exact (kernel_cont (s:=fun x => line x (-height)) (by unfold line; fun_prop)
      (continuousAt_const (y:=z)) (by rw [line_re]; exact ha.trans hx)
      (bottom_den_ne _ _) ζ).continuousWithinAt
  have hi := ray_int (C:=Real.exp (slack B - (106/100)*N) * Real.exp (-(1/1000)*|z|))
    ha.le (by norm_num : -(1/1000:ℝ) < 0) (by positivity) hc
    (fun x hx => (h.bottom_bound hx z).trans_eq (by ring))
  exact ⟨hi.1,hi.2.trans_eq (by ring)⟩

lemma Window.kernel_shift (h : Window B N ζ) (z : ℝ) :
    ‖upper (kernel N ζ z) (start N) height - 4 * π * I * rawRes N ζ z‖ ≤
      1000 * Real.exp (slack B - (106/100)*N) * Real.exp (-(1/1000)*|z|) := by
  have hc : Tendsto (fun x => up (kernel N ζ z) x height) atTop (𝓝 0) := by
    apply up_tends_zero (C:=2 * Real.exp (overhead (level N z) ζ)) height_pos.le
      (by norm_num : -(1/4:ℝ) < 0)
    filter_upwards [eventually_ge_atTop 10000,eventually_ge_atTop (2*(level N z+1))]
      with x hx hx' t ht
    exact right_bound hx ht ζ N z hx'
  have hl : ∀ᶠ b : ℝ in atTop, loop (kernel N ζ z) (start N) b height =
      4 * π * I * rawRes N ζ z :=
    (eventually_gt_atTop _).mono fun b hb => kernel_loop h.large ζ z hb
  obtain ⟨hi,hb⟩ := h.kernel_bottom z
  rw [shift (kernel_top_int h.large ζ z) hi hc hl,add_sub_cancel_right]
  exact hb

def shiftCost (B : ℝ) := 1000 * Real.exp (slack B) * ∫ z : ℝ, Real.exp (-(1/1000)*|z|)

theorem Window.tail_error (h : Window B N ζ) (hi : Integrable (rawRes N ζ)) :
    ‖tail N ζ (logistic N) - 4 * π * I * ∫ z, rawRes N ζ z‖ ≤
      shiftCost B * Real.exp (-(106/100)*N) := by
  obtain ⟨hu,he⟩ := tail_fubini h.large ζ
  rw [he]
  erw [← integral_const_mul,← integral_sub hu (hi.const_mul _)]
  have hm := (exp_abs_integrable (by norm_num : -(1/1000:ℝ) < 0)).const_mul
    (1000 * Real.exp (slack B - (106/100)*N))
  refine (norm_integral_le_of_norm_le hm (ae_of_all _ fun z => h.kernel_shift z)).trans_eq ?_
  rw [integral_const_mul,sub_eq_add_neg,Real.exp_add,shiftCost]
  ring_nf

end MMSE.Inverse.Mellin
