import UMAsymptotic

/-! # Lower bound on moving frequency boxes for the logistic Mellin tail -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin

private lemma cancel_scale {N : ℝ} (hN : 0 < N) (k : ℕ) :
    N^k * Real.exp N * (Real.exp (-N) / N^(k+1)) = 1/N := by
  rw [Real.exp_neg,pow_succ]
  field_simp

/-- On every fixed-width box around the target frequency, the central logistic
Mellin tail has size at least exp(−N) up to a uniform polynomial factor. -/
theorem lower (B T : ℝ) :
    ∃ K : ℕ, ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ,
      |ζ.re-N^2/π| ≤ T → |ζ.im| ≤ B → Real.exp (-N) / N^K ≤ ‖tail N ζ (logistic N)‖ := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2*(B+1)+1)
  refine ⟨k+2+1,frame_out (B:=B) (T:=T)
    (P:=fun p => Real.exp (-p.1) / p.1^(k+2+1) ≤ ‖tail p.1 p.2 (logistic p.1)‖) ?_⟩
  have ha := (frame_N (B:=B) (T:=T)).const_div_atTop 1
  have ht := ha.eventually_lt asymptotic.norm (norm_pos_iff.mpr asymptotic_ne)
  filter_upwards [frame_pos,frame_normal hk,ht] with p hp hn hs
  rw [norm_mul] at hs
  refine le_of_lt (lt_of_mul_lt_mul_left ?_ (norm_nonneg (normal p.1 p.2)))
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq
    (cancel_scale hp (k+2))) hs

end MMSE.Inverse.Mellin
