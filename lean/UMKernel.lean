import UMBounds

/-! # Integrable majorants for the two rays and the vertical connectors -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {N x t B A : ℝ} {ζ : ℂ}

lemma line_power_fixed (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0) (ζ : ℂ) :
    ‖(line x t)^expo ζ‖ ≤ Real.exp (slack |ζ.im| + x/1000 + |ζ.re| * π) :=
  cpow_bound_fixed ζ (line_norm hx ht).1 ((line_norm hx ht).2.trans (by linarith))

lemma kernel_ray (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0)
    (hc : 0 ≤ Real.cos (t/2)) (N z b : ℝ) (hb : ‖(line x t)^expo ζ‖ ≤ Real.exp b) :
    ‖kernel N ζ z (line x t)‖ ≤
      Real.exp (b - 49/100*z^2/x - max 0 (x/2-level N z)) := by
  have hd := den_bound (s:=line x t) (by simpa using hc) (level N z)
  rw [line_re] at hd
  rw [kernel,norm_div,Real.exp_sub]
  exact div_le_div₀ (Real.exp_nonneg _) (num_bound hx ht hb z) (Real.exp_pos _) hd

lemma real_den_ne (A x : ℝ) : den A x ≠ 0 := by
  have h := den_bound (s:=(x:ℂ)) (by simp) A
  exact norm_pos_iff.mp ((Real.exp_pos _).trans_le h)

lemma bottom_den_ne (A x : ℝ) : den A (line x (-height)) ≠ 0 := by
  have h := den_bound (s:=line x (-height)) (by rw [line_im]; exact cos_bottom) A
  exact norm_pos_iff.mp ((Real.exp_pos _).trans_le h)

lemma vertical_den_ne (hN : 10000 ≤ N) (t z : ℝ) :
    den (level N z) (line (start N) t) ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (den_vertical hN t z))

private lemma gate_loss (x N z : ℝ) :
    3/10 * (x/2 - N - |z|) ≤ max 0 (x/2-level N z) := by
  linarith [le_max_left (0:ℝ) (x/2-level N z),le_max_right (0:ℝ) (x/2-level N z),level_le N z]

def overhead (N : ℝ) (ζ : ℂ) := slack |ζ.im| + |ζ.re| * π + N

lemma real_bound (hN : 10000 ≤ N) (hx : start N ≤ x) (ζ : ℂ) (z : ℝ) :
    ‖kernel N ζ z x‖ ≤
      Real.exp (overhead N ζ) * Real.exp (-(1/100)*x) * Real.exp (-(1/100)*|z|) := by
  have hx' := (start_large hN).trans hx
  have hp : 0 < x := by linarith
  have ht : (0:ℝ) ∈ Icc (-height) 0 := ⟨by linarith [height_pos],le_rfl⟩
  have h := kernel_ray hx' ht (by simp) N z _ (line_power_fixed hx' ht ζ)
  rw [line_zero] at h
  refine h.trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h₁ : 31/100*|z| ≤ 13/100*x + 49/100*z^2/x := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hp]
    nlinarith [sq_nonneg (x-2*|z|),sq_abs z,mul_nonneg hp.le (abs_nonneg z)]
  unfold overhead
  linarith [gate_loss x N z]

lemma vertical_bound (hN : 10000 ≤ N) (ht : t ∈ Icc (-height) 0) (ζ : ℂ) (z : ℝ) :
    ‖kernel N ζ z (line (start N) t)‖ ≤
      (2 * Real.exp (overhead N ζ)) * Real.exp (-(49/100/start N)*z^2) := by
  have hx := start_large hN
  have hb : ‖(line (start N) t)^expo ζ‖ ≤ Real.exp (overhead N ζ) :=
    (line_power_fixed hx ht ζ).trans (Real.exp_le_exp.mpr (by unfold start overhead; linarith))
  rw [kernel,norm_div]
  refine (div_le_div₀ (Real.exp_nonneg _) (num_bound hx ht hb z)
    (by norm_num : (0:ℝ) < 1/2) (den_vertical hN t z)).trans_eq ?_
  rw [Real.exp_sub,div_eq_mul_inv _ (Real.exp _),← Real.exp_neg,
    show -(49/100*z^2/start N) = -(49/100/start N)*z^2 by ring]
  ring

lemma right_bound (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0)
    (ζ : ℂ) (N z : ℝ) (hx' : 2*(level N z+1) ≤ x) :
    ‖kernel N ζ z (line x t)‖ ≤
      2 * Real.exp (overhead (level N z) ζ) * Real.exp (-(1/4)*x) := by
  rw [kernel,norm_div]
  have h := num_bound hx ht (line_power_fixed hx ht ζ) z
  refine (div_le_div₀ (Real.exp_nonneg _) h (by positivity) (den_right hx' t)).trans ?_
  rw [div_div_eq_mul_div,mul_comm _ 2,mul_div_assoc,← Real.exp_sub,mul_assoc,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hp : 0 < x := by linarith
  unfold overhead
  linarith [show 0 ≤ 49/100*z^2/x from by positivity]

/-- Lower frequency and upper imaginary part used in both contour shifts. -/
structure Window (B N : ℝ) (ζ : ℂ) : Prop where
  large : 10000 ≤ N
  freq : 99/100 * N^2 ≤ π * ζ.re
  band : |ζ.im| ≤ B

lemma Window.pos (h : Window B N ζ) : 0 < N := by linarith [h.large]

lemma Window.omega (h : Window B N ζ) : 0 < ζ.re := by
  have hn := h.pos
  have hp : 0 < π * ζ.re := lt_of_lt_of_le (by positivity) h.freq
  exact pos_of_mul_pos_right hp Real.pi_pos.le

lemma Window.angle {s : ℂ} (h : Window B N ζ) (hs : s.im < 0) :
    ζ.re * s.arg ≤ ζ.re * s.im / ‖s‖ := by
  have ht := Real.sin_le (neg_pos.mpr (Complex.arg_neg_iff.mpr hs)).le
  rw [Real.sin_neg,Complex.sin_arg] at ht
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) h.omega.le

lemma Window.bottom_angle (h : Window B N ζ) (hx : 10000 ≤ x) :
    ζ.re * (line x (-height)).arg ≤ -(49/10)*N^2/x := by
  have ht : -height ∈ Icc (-height) 0 := ⟨le_rfl,by linarith [height_pos]⟩
  have hp : 0 < x := by linarith
  have hw : 0 < ‖line x (-height)‖ := one_pos.trans_le (line_norm hx ht).1
  refine (h.angle (s:=line x (-height)) (by rw [line_im]; linarith [height_pos])).trans ?_
  rw [line_im,mul_neg,neg_div,neg_mul,neg_div,neg_le_neg_iff,div_le_div_iff₀ hp hw]
  calc
    _ ≤ 49/10*N^2*(1001/1000*x) := mul_le_mul_of_nonneg_left (line_norm hx ht).2 (by positivity)
    _ ≤ _ := by
      unfold height
      nlinarith [mul_le_mul_of_nonneg_right h.freq hp.le,mul_nonneg (sq_nonneg N) hp.le]

private lemma shifted_loss (hx : 0 < x) (N z : ℝ) :
    x/1000 - 49/10*N^2/x - 49/100*z^2/x - max 0 (x/2-level N z) ≤
      -(106/100)*N - x/1000 - |z|/1000 := by
  have h₁ : 136/100*N + 301/1000*|z| - 148/1000*x ≤
      49/10*N^2/x + 49/100*z^2/x := by
    rw [← add_div,le_div_iff₀ hx]
    nlinarith [sq_nonneg (490*N-68*x),sq_nonneg (980*|z|-301*x),sq_abs z]
  linarith [gate_loss x N z]

lemma Window.bottom_bound (h : Window B N ζ) (hx : start N ≤ x) (z : ℝ) :
    ‖kernel N ζ z (line x (-height))‖ ≤
      Real.exp (slack B - (106/100)*N) * Real.exp (-(1/1000)*x) *
        Real.exp (-(1/1000)*|z|) := by
  have hx' := (start_large h.large).trans hx
  have ht : -height ∈ Icc (-height) 0 := ⟨le_rfl,by linarith [height_pos]⟩
  have hl := line_norm hx' ht
  have hm := cpow_bound (x:=x) h.band hl.1 (hl.2.trans (by linarith))
  refine (kernel_ray hx' ht cos_bottom N z _ hm).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h₂ := h.bottom_angle hx'
  rw [neg_mul,neg_div] at h₂
  linarith [h₂,shifted_loss (show 0 < x by linarith) N z]

end MMSE.Inverse.Mellin
