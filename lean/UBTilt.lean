import UBContour

/-! # Geometry of a tilted contour at a moving Mellin frequency -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Mellin

open Metric
open Complex (I)
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}

def steep (N : ℝ) := height / start N

structure Tilt (C K N : ℝ) (ζ : ℂ) : Prop where
  large : 16 ≤ C
  level : 10000 ≤ N
  flat : steep N ≤ 1/20
  angle : steep N ≤ π/(C+10*Real.log C)/4
  re : 9/10 * (N^2 / π) ≤ ζ.re
  im : |ζ.im| ≤ K

lemma tilt_eventually (hC : 16 ≤ C) (K : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.re-N^2/π| ≤ K → |ζ.im| ≤ K → Tilt C K N ζ := by
  have ha : Tendsto start atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2)
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3))
  have hb : Tendsto steep atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
  have hC' : 0 < C+10*Real.log C := by linarith [Real.log_nonneg (show 1 ≤ C by linarith)]
  have hc : Tendsto (fun N : ℝ => N^2/π) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).atTop_div_const Real.pi_pos
  filter_upwards [eventually_ge_atTop (10000:ℝ),
    hb.eventually (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num)),
    hb.eventually (gt_mem_nhds (show 0 < π/(C+10*Real.log C)/4 by positivity)),
    hc.eventually (eventually_ge_atTop (10*K))] with N hn hf ha' hx
  exact fun ζ hr hi =>
    ⟨hC,hn,hf.le,ha'.le,by linarith [(abs_le.mp hr).1],hi⟩

namespace Tilt

lemma N_pos (h : Tilt C K N ζ) : 0 < N := by linarith [h.level]
lemma start_ge (h : Tilt C K N ζ) : 1 ≤ start N := by unfold start; linarith [h.level]
lemma start_pos (h : Tilt C K N ζ) : 0 < start N := by linarith [h.start_ge]
lemma pos (h : Tilt C K N ζ) : 0 < steep N := div_pos height_pos h.start_pos
lemma height_eq (h : Tilt C K N ζ) : steep N * start N = height :=
  div_mul_cancel₀ _ h.start_pos.ne'
lemma re_pos (h : Tilt C K N ζ) : 0 < ζ.re := lt_of_lt_of_le (by have := h.N_pos; positivity) h.re

lemma dir_bound (h : Tilt C K N ζ) : ‖dir (steep N)‖ ≤ 2 := by
  refine (norm_sub_le (1:ℂ) _).trans ?_
  simp only [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg h.pos.le]
  linarith [h.flat]

lemma sector (h : Tilt C K N ζ) (hx : 0 < x)
    (hs : s ∈ ball (x:ℂ) (2*steep N*x)) : Sector C s ∧ s.re < 11*x/10 := by
  rw [mem_ball,dist_eq_norm] at hs
  have ha := (Complex.abs_re_le_norm _).trans_lt hs
  have hb := (Complex.abs_im_le_norm _).trans_lt hs
  rw [Complex.sub_re,Complex.ofReal_re] at ha
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hb
  have ht := mul_le_mul_of_nonneg_right h.flat hx.le
  have hr := abs_lt.mp ha
  refine ⟨⟨h.large,by linarith [hr.1],?_⟩,by linarith [hr.2]⟩
  have hu : 4*steep N ≤ π/(C+10*Real.log C) := by linarith [h.angle]
  refine hb.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu (by linarith [hr.1])))
  nlinarith [mul_le_mul_of_nonneg_left (show x ≤ 2*s.re by linarith [hr.1]) h.pos.le]

lemma on_line (h : Tilt C K N ζ) (hx : 0 < x) (ht : t ∈ Icc (-(steep N*x)) 0) :
    Sector C (line x t) := by
  apply (h.sector hx ?_).1
  rw [mem_ball,line_dist,abs_of_nonpos ht.2]
  nlinarith [ht.1,mul_pos h.pos hx]


lemma attenuate (h : Tilt C K N ζ) (hx : 0 < x) (ht : t ≤ 0) :
    ζ.re * (line x t).arg ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos h.re_pos.le ?_
  rcases ht.eq_or_lt with rfl | ht'
  · rw [line_zero, Complex.arg_ofReal_of_nonneg hx.le]
  · exact (Complex.arg_neg_iff.mpr (by simpa only [line_im] using ht')).le

lemma discount (h : Tilt C K N ζ) (hx : 0 < x) :
    ζ.re * (radial (steep N) x).arg ≤ -5*N/2 := by
  have ha : (radial (steep N) x).arg < 0 := by
    rw [Complex.arg_neg_iff,radial,line_im]
    exact neg_neg_of_pos (mul_pos h.pos hx)
  have hb : 9/10 * steep N ≤ -(radial (steep N) x).arg := by
    refine le_trans ?_ (Real.sin_le (neg_nonneg.mpr ha.le))
    rw [Real.sin_neg,Complex.sin_arg,radial,line_im,neg_div,neg_neg]
    have hnorm : 0 < ‖line x (-(steep N*x))‖ :=
      lt_of_lt_of_le (by simpa only [line_re] using hx :
        0 < (line x (-(steep N*x))).re) (Complex.re_le_norm _)
    rw [le_div_iff₀ hnorm,mul_comm (9/10:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    have hu := norm_add_le (x:ℂ) (((-(steep N*x):ℝ):ℂ)*I)
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hx.le,
      norm_neg,Real.norm_of_nonneg (mul_pos h.pos hx).le] at hu
    unfold line
    linarith [mul_le_mul_of_nonneg_right h.flat hx.le]

  have hn := h.N_pos
  have he : 9/10 * (N^2/π) * (9/10*steep N) = 27*N/10 := by
    unfold steep height start
    field_simp
    ring
  have hu := mul_le_mul h.re hb (by have := h.pos; positivity) h.re_pos.le
  linarith

end Tilt

end Mellin

end Inverse

end MMSE
