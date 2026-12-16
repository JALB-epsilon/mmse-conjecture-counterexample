import MResolutionA

/-! # Normalization of the kernel and its even Gaussian moments -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b c d δ s t r x y z h T C : ℝ} {m n k j : ℕ} {f g : ℝ → ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


theorem kappa_half : kappa 0 = 1/2 := by
  let F := fun x => Real.arctan (Real.exp x)
  have hd (u) : HasDerivAt F (profile u) u := by
    refine ((Real.hasDerivAt_arctan _).comp u (Real.hasDerivAt_exp u)).congr_deriv ?_
    rw [profile,Real.exp_neg]
    field_simp
    ring
  have hb : Tendsto F atBot (𝓝 0) := by
    simpa only [Real.arctan_zero] using
      (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
  have ht : Tendsto F atTop (𝓝 (π/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
  rw [kappa_zero,integral_of_hasDerivAt_of_tendsto hd profile_int hb ht]
  field_simp
  ring

def kernelMoment (n : ℕ) := ∫ u : ℝ, u^n*heat 1 u

lemma kernel_int (n : ℕ) : Integrable (fun u : ℝ => u^n*heat 1 u) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
    (s:=n) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  simp only [Real.rpow_natCast] at h
  exact h.congr (Eventually.of_forall fun u => by
    dsimp only [heat]
    rw [show -(1/2:ℝ)*u^2 = -1*u^2/2 by ring])

lemma kernel_rec (n : ℕ) : kernelMoment (n+2) = (n+1:ℝ)*kernelMoment n := by
  let U := fun x : ℝ => x^(n+1)
  let V := heat 1
  let U' := fun x : ℝ => (n+1:ℝ)*x^n
  let V' := fun x : ℝ => -(x*V x)
  have hU (x) : HasDerivAt U (U' x) x := by
    simpa [U,U'] using hasDerivAt_pow (n+1) x
  have hV (x) : HasDerivAt V (V' x) x := by
    refine (((hasDerivAt_pow 2 x).const_mul (-1:ℝ) |>.div_const 2).exp).congr_deriv ?_
    unfold V' V heat
    norm_num
    ring
  have he : (fun x => U x*V' x) = fun x => -(x^(n+2)*heat 1 x) := by
    ext x
    simp only [U,V',V,pow_succ]
    ring
  have hf : (fun x => U' x*V x) = fun x => (n+1:ℝ)*(x^n*heat 1 x) := by
    ext x
    simp [U',V,mul_assoc]
  have hi : Integrable (U*V') := by
    change Integrable (fun x => U x*V' x)
    rw [he]
    exact (kernel_int (n+2)).neg
  have hj : Integrable (U'*V) := by
    change Integrable (fun x => U' x*V x)
    rw [hf]
    exact (kernel_int n).const_mul _
  have hx := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hU x)
    (fun x _ => hV x) hi hj (kernel_int (n+1))
  rw [he,hf,integral_neg,integral_const_mul,neg_inj] at hx
  exact hx

lemma kernel_even (n : ℕ) :
    kernelMoment (2*n) = √(2*π)*((2*n).factorial:ℝ)/(2^n*n.factorial) := by
  induction n with
  | zero =>
    have he (x : ℝ) : heat 1 x = Real.exp (-(1/2:ℝ)*x^2) := by unfold heat; ring_nf
    simp only [kernelMoment,mul_zero,pow_zero,one_mul,he,integral_gaussian]
    norm_num [show π/(1/2)=2*π by ring]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega,kernel_rec,ih,Nat.factorial_succ,
      Nat.factorial_succ (2*n),Nat.factorial_succ n]
    push_cast
    field_simp
    ring


end MMSE
