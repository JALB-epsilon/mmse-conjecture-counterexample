import UMShift

/-! # Contribution of the first logistic pole -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {B N A b : ℝ} {ζ : ℂ}

def point (A : ℝ) := line (2*A) (-(2*π))

def rawRes (N : ℝ) (ζ : ℂ) (z : ℝ) := num ζ z (point (level N z))

lemma point_eq (A : ℝ) : point A = 2 * ((A:ℂ) - π*I) := by
  unfold point line
  push_cast
  ring

lemma point_exp (A : ℝ) : Complex.exp (point A / 2 - A) = -1 := by
  rw [point_eq,show (2*((A:ℂ)-π*I))/2 - A = -(π*I) by ring,
    Complex.exp_neg,Complex.exp_pi_mul_I]
  norm_num

lemma point_den (A : ℝ) : den A (point A) = 0 := by rw [den,point_exp,add_neg_cancel]

lemma point_deriv (A : ℝ) : deriv (den A) (point A) = -1/2 := by
  have hd := (((((hasDerivAt_id' (point A)).div_const 2).sub_const (A:ℂ)).cexp).const_add 1)
  rw [point_exp] at hd
  exact (hd.congr_deriv (by ring)).deriv

lemma point_unique {s : ℂ} (hs : s.im ∈ Icc (-height) 0) (hn : den A s = 0) :
    s = point A := by
  have he : Complex.exp (s/2 - A + π*I) = 1 := by
    unfold den at hn
    rw [Complex.exp_add,Complex.exp_pi_mul_I]
    linear_combination -hn
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have hi := congrArg Complex.im hk
  norm_num [Complex.mul_im,Complex.mul_re] at hi
  have hk₀ : k = 0 := by
    have hl : -(5*π) ≤ s.im := hs.1
    rcases lt_trichotomy k 0 with hl'|he'|hr'
    · have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le,Real.pi_pos]
    · exact he'
    · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le,Real.pi_pos,hs.2]
  rw [hk₀,Int.cast_zero,zero_mul] at hk
  rw [point_eq]
  linear_combination 2 * hk

lemma num_diff {s : ℂ} (hs : 0 < s.re) (ζ : ℂ) (z : ℝ) :
    DifferentiableAt ℂ (num ζ z) s := by
  have hn : s ≠ 0 := by intro he; simp [he] at hs
  have h₁ : DifferentiableAt ℂ (fun t => t ^ expo ζ) s :=
    ((hasDerivAt_id' s).differentiableAt).cpow_const (Complex.mem_slitPlane_iff.mpr (.inl hs))
  exact (h₁.mul ((differentiableAt_const _).div
    (((hasDerivAt_id' s).differentiableAt).const_mul _) (mul_ne_zero (by norm_num) hn)).cexp).mul_const _

lemma kernel_loop (hN : 10000 ≤ N) (ζ : ℂ) (z : ℝ) (hb : 2 * level N z < b) :
    loop (kernel N ζ z) (start N) b height = 4 * π * I * rawRes N ζ z := by
  have ha : start N < (point (level N z)).re := by
    rw [point,line_re,start]
    linarith [level_ge N z]
  have hb' : (point (level N z)).re < b := by rw [point,line_re]; exact hb
  have hl : -height < (point (level N z)).im := by
    rw [height,point,line_im]; linarith [Real.pi_pos]
  have hu : (point (level N z)).im < 0 := by rw [point,line_im]; linarith [Real.pi_pos]
  have hF : DifferentiableOn ℂ (num ζ z) (rect (start N) b height) :=
    fun s hs => (num_diff (lt_of_lt_of_le (by linarith [start_large hN] : 0 < start N)
      hs.1.1) ζ z).differentiableWithinAt
  have hG : DifferentiableOn ℂ (den (level N z)) (rect (start N) b height) := by
    unfold den; fun_prop
  have he := loop_residue ha hb' hl hu hF hG (point_den _)
    (by rw [point_deriv]; norm_num)
    (fun s hs hne hz => hne (point_unique hs.2 hz))
  unfold kernel rawRes
  rw [he,point_deriv]
  ring

end MMSE.Inverse.Mellin
