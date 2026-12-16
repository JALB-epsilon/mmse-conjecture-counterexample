import UFAngle

/-! # Mellin estimates for analytic profiles on a sector -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

open Complex (I)
variable {F : ℂ → ℂ} {A B K a b x y θ : ℝ} {f : ℝ → ℝ} {ζ : ℂ}

structure LogBound (A K b : ℝ) (F : ℂ → ℂ) : Prop where
  large : 16 ≤ A
  nn : 0 ≤ b
  analytic : ∀ s : ℂ, Sector A s → AnalyticAt ℂ F s
  bound : ∀ z : ℂ, |z.im| ≤ width A →
    Real.exp (K * |z.re|) * ‖F (Complex.exp z)‖ ≤ b * Real.exp (-|z.re|)

namespace LogBound

lemma raw (h : LogBound A K b F) (hz : |ζ.im| ≤ K)
    {z : ℂ} (ht : |z.im| ≤ width A) :
    ‖Complex.exp (-I*ζ*z) * F (Complex.exp z)‖ ≤
      Real.exp (ζ.re*z.im) * b * Real.exp (-|z.re|) := by
  rw [norm_mul,transform_norm,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (h.bound z ht)
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

lemma line (h : LogBound A K b F) (hy : |y| ≤ width A) (ζ : ℂ) :
    Continuous (fun x : ℝ =>
      Complex.exp (-I*ζ*(x+y*I)) * F (Complex.exp (x+y*I))) := by
  refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun x => ?_)
  exact (h.analytic _ (log_sector h.large (z:=x+y*I) (by simpa))).continuousAt.comp
    (f:=fun x : ℝ => Complex.exp (x+y*I)) (by fun_prop)

lemma basic (h : LogBound A K b F) (ζ : ℂ) :
    Continuous (fun x : ℝ => Complex.exp (-I*ζ*x) * F (Complex.exp x)) := by
  simpa using h.line (y:=0) (by simpa using (width_pos h.large).le) ζ

lemma integrable (h : LogBound A K b F) (hz : |ζ.im| ≤ K) :
    Integrable (fun x : ℝ => Complex.exp (-I*ζ*x) * F (Complex.exp x)) := by
  apply line_int (b:=b) (h.basic ζ)
  intro x
  simpa using h.raw hz (z:=x) (by simpa using (width_pos h.large).le)

lemma holomorphic (h : LogBound A K b F) (hz : |ζ.im| < K) :
    AnalyticAt ℂ (trans F) ζ := by
  refine holomorphic_integral (exp_abs_int.const_mul b)
    (fun z => (h.basic z).aestronglyMeasurable) ?_
  filter_upwards [(Complex.continuous_im.abs.continuousAt (x:=ζ)).eventually
    (gt_mem_nhds hz)] with u hu
  intro x
  refine ⟨by fun_prop,?_⟩
  simpa using h.raw (ζ:=u) (le_of_lt hu) (z:=x) (by simpa using (width_pos h.large).le)

lemma cost_bound_at (h : LogBound A K b F) (hz : |ζ.im| ≤ K)
    (hy : |y| ≤ width A) :
    ‖trans F ζ‖ ≤ Real.exp (ζ.re*y) * b * 2 := by
  let G := fun z => Complex.exp (-I*ζ*z) * F (Complex.exp z)
  have hg : ∀ z : ℂ, |z.im| ≤ |y| → DifferentiableAt ℂ G z := by
    intro z ht
    apply DifferentiableAt.mul (by fun_prop)
    exact (h.analytic _ (log_sector h.large (ht.trans hy))).differentiableAt.comp
      (f:=Complex.exp) z (by fun_prop)
  have hm : ∀ z : ℂ, |z.im| ≤ |y| → ‖G z‖ ≤
      Real.exp (|ζ.re| * |y|) * b * Real.exp (-|z.re|) := by
    intro z ht
    refine (h.raw hz (ht.trans hy)).trans ?_
    have hh : ζ.re*z.im ≤ |ζ.re| * |y| :=
      (le_abs_self _).trans (by rw [abs_mul];gcongr)
    gcongr
    exact h.nn
  change ‖∫ x : ℝ, G x‖ ≤ _
  rw [horizontal hg hm]
  apply line_bound (h.line hy ζ)
  exact fun x => by simpa using h.raw hz (z:=x+y*I) (by simpa)

theorem decay (h : LogBound A K b F) (hz : |ζ.im| ≤ K) :
    ‖trans F ζ‖ ≤ 2*b * Real.exp (-width A * |ζ.re|) := by
  rcases le_total 0 ζ.re with h0|h0
  · convert h.cost_bound_at hz (y:=-width A) (by simp [abs_of_pos (width_pos h.large)])
      using 1
    rw [abs_of_nonneg h0,mul_neg,neg_mul,mul_comm ζ.re]
    ring
  convert h.cost_bound_at hz (y:=width A) (by simp [abs_of_pos (width_pos h.large)])
    using 1
  rw [abs_of_nonpos h0,neg_mul_neg,mul_comm ζ.re]
  ring

theorem weighted (h : LogBound A K b F) (hz : |ζ.im| ≤ K) :
    cost ζ.re * ‖trans F ζ‖ ≤ 2*b * Real.exp (A+10*Real.log A+4) := by
  refine (mul_le_mul_of_nonneg_left (h.decay hz) (cost_pos _).le).trans ?_
  rw [mul_left_comm,← pi_div_width]
  exact mul_le_mul_of_nonneg_left (cost_balance (width_pos h.large) _)
    (mul_nonneg (by norm_num) h.nn)

theorem small (h : LogBound A K b F) (hk : 0 ≤ K)
    (he : ∀ x : ℝ, F ↑(Real.exp x) = ↑(f x)) :
    Small f (2*b * Real.exp (A+10*Real.log A+4)) := by
  have hi := h.integrable (ζ:=0) (by simpa)
  have hc := h.basic 0
  simp only [mul_zero,zero_mul,Complex.exp_zero,one_mul,← Complex.ofReal_exp,he] at hi hc
  refine ⟨by simpa using Complex.continuous_re.comp hc,by simpa using hi.re,fun ω => ?_⟩
  simpa only [Complex.ofReal_re,trans,← Complex.ofReal_exp,he,spec] using
    h.weighted (ζ:=ω) (by simpa)


end LogBound

end Inverse

end MMSE
