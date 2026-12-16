import UJLog

/-! # Local analyticity and the quadratic coefficient of log cosh -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {z : ℂ} {r N : ℝ}

def good := {z : ℂ | 0 < (step z).re}

lemma good_open : IsOpen good := by
  unfold good
  exact isOpen_lt continuous_const (by unfold step; fun_prop)

lemma zero_good : (0:ℂ) ∈ good := by
  simpa [good] using step_real_pos 0

lemma diag_good (hr : 0 ≤ r) : diag r ∈ good := by
  rcases hr.eq_or_lt with he|hp
  · rw [← he,diag_zero]; exact zero_good
  · exact step_pos (by rwa [diag_re])

lemma L_diff (hz : z ∈ good) : DifferentiableAt ℂ L z := by
  have hs : DifferentiableAt ℂ step z := by unfold step; fun_prop
  exact (hasDerivAt_id' z).differentiableAt.add
    (hs.clog (Complex.mem_slitPlane_iff.mpr (.inl hz)))

lemma L_deriv (hz : z ∈ good) : deriv L z = Complex.tanh z := by
  have he : Complex.cosh =ᶠ[𝓝 z] (fun x => Complex.exp (L x)) :=
    (good_open.eventually_mem hz).mono fun _ hx => (exp_L hx).symm
  have hd := ((L_diff hz).hasDerivAt.cexp.congr_of_eventuallyEq he).unique
    (Complex.hasDerivAt_cosh z)
  rw [exp_L hz] at hd
  rw [Complex.tanh_eq_sinh_div_cosh,eq_div_iff (cosh_nz hz),mul_comm]
  exact hd

lemma tanh_diff (hz : z ∈ good) : DifferentiableAt ℂ Complex.tanh z := by
  rw [show Complex.tanh = fun z => Complex.sinh z / Complex.cosh z from
    funext Complex.tanh_eq_sinh_div_cosh]
  exact (Complex.hasDerivAt_sinh z).differentiableAt.div
    (Complex.hasDerivAt_cosh z).differentiableAt (cosh_nz hz)

lemma tanh_deriv_zero : deriv Complex.tanh 0 = 1 := by
  rw [show Complex.tanh = fun z => Complex.sinh z / Complex.cosh z from
    funext Complex.tanh_eq_sinh_div_cosh]
  erw [((Complex.hasDerivAt_sinh 0).div (Complex.hasDerivAt_cosh 0) (by simp)).deriv]
  simp

lemma pole_re (N : ℝ) (z : ℂ) : (pole N z).re = 2 * (N + (L z).re) := by
  norm_num [pole,Complex.mul_re]
lemma pole_im (N : ℝ) (z : ℂ) : (pole N z).im = 2 * ((L z).im - π) := by
  norm_num [pole,Complex.mul_im]

lemma res_diff (hz : z ∈ good) (hp : 0 < (pole N z).re) (ζ : ℂ) :
    DifferentiableAt ℂ (res N ζ) z := by
  have hn : pole N z ≠ 0 := by intro he; simp [he] at hp
  have h₁ : DifferentiableAt ℂ (pole N) z :=
    (((L_diff hz).const_add (N:ℂ)).sub_const (π*I)).const_mul _
  have h₂ := h₁.cpow_const (c:=expo ζ) (Complex.mem_slitPlane_iff.mpr (.inl hp))
  have h₃ := ((((hasDerivAt_id' z).differentiableAt.pow 2).neg).div
    (h₁.const_mul 2) (mul_ne_zero (by norm_num) hn)).cexp
  exact (h₂.mul h₃).mul ((tanh_diff hz).pow 2)

lemma dslope_zero_mul (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z

lemma slopeL_diff : DifferentiableOn ℂ (dslope L 0) good := by
  rw [Complex.differentiableOn_dslope (good_open.mem_nhds zero_good)]
  exact fun _ hz => (L_diff hz).differentiableWithinAt

lemma slopeL_deriv : deriv (dslope L 0) 0 = 1/2 := by
  let H := dslope L 0
  have hd : DifferentiableOn ℂ H good := slopeL_diff
  have he : Complex.tanh =ᶠ[𝓝 0] (fun z => H z + z * deriv H z) := by
    filter_upwards [good_open.eventually_mem zero_good] with z hz
    have h : L = fun z => z * H z := funext fun z => by
      simp only [H,dslope_zero_mul,L_zero,sub_zero]
    rw [← L_deriv hz,h]
    erw [((hasDerivAt_id' z).mul
      (hd.differentiableAt (good_open.mem_nhds hz)).hasDerivAt).deriv,one_mul]
  have h₁ := (hd.differentiableAt (good_open.mem_nhds zero_good)).hasDerivAt
  have h₂ := ((hd.deriv good_open).differentiableAt (good_open.mem_nhds zero_good)).hasDerivAt
  have h := (h₁.add ((hasDerivAt_id' 0).mul h₂)).congr_of_eventuallyEq he
  have h' := h.deriv
  rw [tanh_deriv_zero,zero_mul,add_zero,one_mul] at h'
  change deriv H 0 = _
  linear_combination -h'/2

end MMSE.Inverse.Mellin
