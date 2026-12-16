import UMBase

/-! # Elementary bounds on the Mellin rectangle -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {N x t z A : ℝ} {s ζ : ℂ}

lemma start_large (hN : 10000 ≤ N) : 10000 ≤ start N := by unfold start; linarith

lemma line_nz {x : ℝ} (hx : 0 < x) (t : ℝ) : line x t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'
  exact hx.ne' h'

lemma line_norm (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0) :
    1 ≤ ‖line x t‖ ∧ ‖line x t‖ ≤ (1001/1000) * x := by
  constructor
  · exact le_trans (by rw [line_re]; linarith : 1 ≤ (line x t).re) (Complex.re_le_norm _)
  · rw [line,Complex.norm_add_mul_I,Real.sqrt_le_iff]
    have h : |t| ≤ 20 := abs_le.mpr ⟨by linarith [ht.1,height_le],by linarith [ht.2]⟩
    exact ⟨by linarith,by nlinarith [sq_abs t,abs_nonneg t]⟩

lemma gaussian_bound (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0) (z : ℝ) :
    ‖Complex.exp (-(z:ℂ)^2 / (2*line x t))‖ ≤ Real.exp (-(49/100)*z^2/x) := by
  have hxp : 0 < x := by linarith
  have hsp : 0 < ‖line x t‖ := lt_of_lt_of_le one_pos (line_norm hx ht).1
  have h : ‖line x t‖^2 ≤ 100/98 * x^2 := by
    nlinarith [pow_le_pow_left₀ hsp.le (line_norm hx ht).2 2,sq_nonneg x]
  rw [Complex.norm_exp,Real.exp_le_exp,← Complex.ofReal_pow]
  simp only [Complex.div_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,zero_mul,zero_div,add_zero,Complex.mul_re,line_re,Complex.normSq_eq_norm_sq,norm_mul]
  norm_num
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg z)]

lemma num_bound (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0)
    {b : ℝ} (hb : ‖(line x t)^expo ζ‖ ≤ Real.exp b) (z : ℝ) :
    ‖num ζ z (line x t)‖ ≤ Real.exp (b - 49/100*z^2/x) := by
  have h₁ : ‖(Real.tanh z : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (Real.abs_tanh_lt_one z).le
  rw [num,norm_mul,norm_pow,norm_mul,sub_eq_add_neg,Real.exp_add,← neg_div,← neg_mul]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) h₁)).trans
      (mul_le_mul hb (gaussian_bound hx ht z) (norm_nonneg _) (Real.exp_nonneg _))

lemma den_bound (h : 0 ≤ Real.cos (s.im/2)) (a : ℝ) :
    Real.exp (max 0 (s.re/2 - a)) ≤ ‖den a s‖ := by
  let w := Complex.exp (s/2-a)
  have hr : 0 ≤ w.re := by
    unfold w
    rw [Complex.exp_re]
    simp only [Complex.sub_im,Complex.div_ofNat_im,Complex.ofReal_im,sub_zero]
    exact mul_nonneg (Real.exp_nonneg _) h
  have h₁ : 1 ≤ ‖1+w‖ :=
    le_trans (by simp [hr] : 1 ≤ (1+w).re) (Complex.re_le_norm _)
  have h₂ : ‖w‖ ≤ ‖1+w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,zero_add]
    nlinarith
  have he : Real.exp (s.re/2 - a) = ‖w‖ := by
    simp [w,Complex.norm_exp]
  change _ ≤ ‖1+w‖
  rcases le_total 0 (s.re/2-a) with hv|hv
  · rwa [max_eq_right hv,he]
  · rwa [max_eq_left hv,Real.exp_zero]

lemma cos_bottom : 0 ≤ Real.cos (-height/2) := by
  rw [height,neg_div,Real.cos_neg,show 5*π/2 = π/2 + 2*π by ring,
    Real.cos_add_two_pi,Real.cos_pi_div_two]

lemma den_vertical (hN : 10000 ≤ N) (t z : ℝ) :
    1/2 ≤ ‖den (level N z) (line (start N) t)‖ := by
  let w := Complex.exp (line (start N) t/2 - level N z)
  have h : ‖w‖ ≤ 1/2 := by
    simp only [w,Complex.norm_exp,Complex.sub_re,Complex.div_ofNat_re,line_re,Complex.ofReal_re]
    rw [show start N/2 - level N z = -(level N z - start N/2) by ring,Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have ht := level_ge N z
    unfold start
    linarith [Real.add_one_le_exp (level N z - 3*N/2/2)]
  have ht := norm_sub_norm_le (1:ℂ) (-w)
  rw [norm_one,norm_neg,sub_neg_eq_add] at ht
  exact le_trans (by linarith : 1/2 ≤ 1-‖w‖) ht

lemma den_right (hx : 2*(A+1) ≤ x) (t : ℝ) :
    Real.exp (x/2-A)/2 ≤ ‖den A (line x t)‖ := by
  let w := Complex.exp (line x t/2-A)
  have h : ‖w‖ = Real.exp (x/2-A) := by simp [w,Complex.norm_exp]
  have h₁ : 2 ≤ ‖w‖ := by rw [h]; linarith [Real.add_one_le_exp (x/2-A)]
  have h₂ := norm_sub_norm_le w (-(1:ℂ))
  rw [norm_neg,norm_one,sub_neg_eq_add,add_comm w] at h₂
  change _ ≤ ‖1+w‖
  linarith

end MMSE.Inverse.Mellin
