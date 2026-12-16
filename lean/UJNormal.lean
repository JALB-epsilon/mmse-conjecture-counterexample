import UJPhase

/-! # Exact factorization of the complex powers on the diagonal -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {N δ t r : ℝ} {ζ : ℂ}

def offset (N : ℝ) : ℂ := N - π*I

def args (N : ℝ) (ζ : ℂ) : Pair := ((offset N)⁻¹, expo ζ * (offset N)⁻¹ / N)

def lead (N : ℝ) (ζ : ℂ) := pole N 0 ^ expo ζ

def normal (N : ℝ) (ζ : ℂ) := ((N:ℂ) * √N) / lead N ζ

lemma offset_ne (N : ℝ) : offset N ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [offset] at hi

lemma pole_zero (N : ℝ) : pole N 0 = 2 * offset N := by rw [pole,L_zero,add_zero,offset]

lemma pole_zero_ne (N : ℝ) : pole N 0 ≠ 0 := by
  rw [pole_zero]; exact mul_ne_zero (by norm_num) (offset_ne N)

lemma pole_zero_pos (hN : 0 < N) : 0 < (pole N 0).re := by
  rw [pole_re,L_zero,Complex.zero_re,add_zero]; positivity

lemma lead_ne (N : ℝ) (ζ : ℂ) : lead N ζ ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (pole_zero_ne N))

lemma pole_mul (N : ℝ) (ζ : ℂ) (r : ℝ) :
    pole N (diag r) = pole N 0 * factor (args N ζ) r := by
  rw [pole_zero,factor,args]
  change _ = 2*offset N * (1 + (offset N)⁻¹ * L (diag r))
  have he : pole N (diag r) = 2 * (offset N + L (diag r)) := by
    rw [pole,offset]; ring
  rw [he]
  have h := offset_ne N
  field_simp

lemma log_prod {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a*b) = Complex.log a + Complex.log b := by
  have ha' := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl ha))
  have hb' := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hb))
  exact Complex.log_mul (by intro h; simp [h] at ha) (by intro h; simp [h] at hb)
    ⟨by linarith,by linarith⟩

lemma phase_mul (hN : 0 < N) (ζ : ℂ) (r : ℝ) :
    (N:ℂ)*r^2*phase (args N ζ) r = Complex.log (factor (args N ζ) r) * expo ζ := by
  rw [phase,factor,← logSlope_mul]
  have hn := Complex.ofReal_ne_zero.mpr hN.ne'
  rw [← J_mul]
  simp only [args]
  field_simp

lemma power_mul (hN : 0 < N) (h : Steep δ (args N ζ)) (hr : r ∈ Icc 0 span) :
    pole N (diag r) ^ expo ζ =
      lead N ζ * Complex.exp (N*r^2*phase (args N ζ) r) := by
  have hp := (h r hr).2.1
  have hf : factor (args N ζ) r ≠ 0 := by intro he; simp [he] at hp
  rw [pole_mul N ζ r,Complex.cpow_def_of_ne_zero (mul_ne_zero (pole_zero_ne N) hf),
    log_prod (pole_zero_pos hN) hp,add_mul,Complex.exp_add,lead,
    Complex.cpow_def_of_ne_zero (pole_zero_ne N),phase_mul hN ζ r]

lemma damp_eq (N : ℝ) (ζ : ℂ) (r : ℝ) :
    Complex.exp (-(diag r)^2 / (2*pole N (diag r))) = damp (args N ζ) r := by
  rw [pole_mul N ζ r,pole_zero,damp]
  congr 1
  change _ = -(diag r)^2 * (offset N)⁻¹ / (4 * factor (args N ζ) r)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_inv_rev,mul_inv_rev,mul_inv_rev]
  ring

end MMSE.Inverse.Mellin
