import UMCost

/-! # The leading term of the logistic Mellin tail -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {B T : ℝ}

lemma decay_tends_zero (k : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => C * x^k * Real.exp (-(c*x))) atTop (𝓝 0) := by
  have hc' : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hc').const_mul (C/c^k)
  rw [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun x => by simp only [Function.comp_apply,mul_pow]; field_simp)

lemma frame_error :
    Tendsto (fun p : Param => normal p.1 p.2 *
      (tail p.1 p.2 (logistic p.1) - 8*π*I * segment p.1 p.2)) (frame B T) (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2*(B+1)+1)
  have hm := (decay_tends_zero (k+2) |errorCost B| (by norm_num : (0:ℝ) < 6/100)).comp
    (frame_N (B:=B) (T:=T))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm
  filter_upwards [frame_window,frame_normal hk,frame_N.eventually eventually_disk]
    with p hw hn hd
  rw [norm_mul]
  have hp := hw.pos
  refine (mul_le_mul hn (hw.tail_segment hd) (norm_nonneg _) (by positivity)).trans ?_
  simp only [Function.comp_apply]
  calc
    _ = errorCost B * p.1^(k+2) * (Real.exp p.1 * Real.exp (-(106/100)*p.1)) := by ring
    _ ≤ _ := by
      rw [← Real.exp_add,show p.1 + -(106/100)*p.1 = -(6/100*p.1) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (Real.exp_nonneg _)

/-- The leading amplitude is independent of both box widths. -/
theorem asymptotic :
    Tendsto (fun p : Param => normal p.1 p.2 * tail p.1 p.2 (logistic p.1))
      (frame B T) (𝓝 (8*π*I * amplitude)) := by
  have h := (frame_error (B:=B) (T:=T)).add (frame_segment.const_mul (8*π*I))
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun _ => by ring)

lemma asymptotic_ne : 8*π*I * amplitude ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) amplitude_ne

end MMSE.Inverse.Mellin
