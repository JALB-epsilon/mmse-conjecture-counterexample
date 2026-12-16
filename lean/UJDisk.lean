import UJRay

/-! # A disk supporting the deformation to the diagonal -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {z : ℂ} {r t N : ℝ}

def disk := ball (8:ℂ) (801/100)

lemma disk_dist (z : ℂ) : dist z 8 ^ 2 = (z.re-8)^2 + z.im^2 := by
  rw [dist_eq_norm_sub,Complex.sq_norm,Complex.normSq_apply]
  norm_num
  ring

lemma disk_small (hz : z ∈ closedBall (8:ℂ) (801/100)) (hn : z.re ≤ 0) :
    -(1/2) < z.im ∧ z.im < 1/2 := by
  have hs := (sq_le_sq₀ (dist_nonneg) (by norm_num : (0:ℝ) ≤ 801/100)).mpr (mem_closedBall.mp hz)
  rw [disk_dist] at hs
  constructor <;> nlinarith [sq_nonneg z.re]

lemma disk_good (hz : z ∈ closedBall (8:ℂ) (801/100)) : z ∈ good := by
  rcases lt_or_ge 0 z.re with hp|hn
  · exact step_pos hp
  have hi := disk_small hz hn
  have hc : 0 < Real.cos (-2*z).im := by
    apply Real.cos_pos_of_mem_Ioo
    norm_num [Complex.mul_im]
    constructor <;> linarith [Real.pi_gt_three]
  change 0 < (step z).re
  rw [step,Complex.div_ofNat_re,Complex.add_re,Complex.one_re,Complex.exp_re]
  positivity

lemma disk_mem (hr : z.re ∈ Icc 0 span) (hi : -z.re ≤ z.im) (hu : z.im ≤ 0) :
    z ∈ disk := by
  apply mem_ball.mpr
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 801/100),disk_dist]
  have hs : z.im^2 ≤ z.re^2 := by nlinarith [hr.1]
  nlinarith [hr.1,hr.2,span_upper]

lemma dia_mem (hr : r ∈ Icc 0 span) : diag r ∈ disk :=
  disk_mem (by rwa [diag_re]) (by rw [diag_re,diag_im]) (by rw [diag_im]; exact neg_nonpos.mpr hr.1)

lemma top_mem (hr : r ∈ Icc 0 span) : (r:ℂ) ∈ disk :=
  disk_mem (by rwa [Complex.ofReal_re]) (by simp [hr.1]) (by simp)

lemma left_mem (ht : t ∈ Icc (-span) 0) : line span t ∈ disk :=
  disk_mem (by rw [line_re]; exact ⟨span_pos.le,le_rfl⟩)
    (by rw [line_re,line_im]; exact ht.1) (by rw [line_im]; exact ht.2)

def OnDisk (N : ℝ) := ∀ z ∈ disk, 0 < (pole N z).re

lemma eventually_disk : ∀ᶠ N in atTop, OnDisk N := by
  have hc : ContinuousOn L (closedBall (8:ℂ) (801/100)) :=
    fun _ hz => (L_diff (disk_good hz)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  filter_upwards [eventually_gt_atTop C] with N hN z hz
  rw [pole_re]
  have h₁ := (Complex.abs_re_le_norm (L z)).trans (hC z (ball_subset_closedBall hz))
  linarith [neg_le_abs (L z).re]

lemma OnDisk.diff (h : OnDisk N) (ζ : ℂ) : DifferentiableOn ℂ (res N ζ) disk :=
  fun _ hz => (res_diff (disk_good (ball_subset_closedBall hz)) (h _ hz) ζ).differentiableWithinAt

end MMSE.Inverse.Mellin
