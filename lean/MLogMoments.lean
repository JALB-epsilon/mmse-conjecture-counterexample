import MResolutionA
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Analytic.Order

/-! # Even log-ratio moments and the derivatives of the oscillatory factor -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b c d δ s t r x y z h T C : ℝ} {m n k j : ℕ} {f g : ℝ → ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


namespace Mixture

variable (P : Mixture ι)

def logMoment (n : ℕ) := ∑' i, P.w i*(P.r i)^n

lemma moments_sum (hp : P.Strip) (n : ℕ) :
    Summable (fun i => P.w i*|P.r i|^n) := by
  refine (hp.mul_right ((n.factorial : ℝ)*2^n)).of_nonneg_of_le
    (fun i => mul_nonneg (P.w_pos i).le (by positivity)) ?_
  intro i
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.w_pos i).le
  have hh := Real.pow_div_factorial_le_exp (|P.r i|/2) (by positivity) n
  rw [div_pow,div_div,div_le_iff₀ (by positivity),mul_comm ((2:ℝ)^n)] at hh
  exact hh

def termD (n : ℕ) (i : ι) (t : ℝ) :=
  P.w i*(P.r i)^n*iteratedDeriv n Real.cos (P.r i*t)

lemma termD_bound (n : ℕ) (i : ι) (t : ℝ) :
    ‖P.termD n i t‖ ≤ P.w i*|P.r i|^n := by
  rw [termD,norm_mul,norm_mul,Real.norm_of_nonneg (P.w_pos i).le,norm_pow,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (mul_nonneg (P.w_pos i).le (by positivity))
    (Real.abs_iteratedDeriv_cos_le_one _ _)

lemma termD_deriv (n : ℕ) (i : ι) (t : ℝ) :
    HasDerivAt (P.termD n i) (P.termD (n+1) i t) t := by
  have hd := ((Real.differentiable_iteratedDeriv_cos n _).hasDerivAt.comp t
    ((hasDerivAt_id' _).const_mul (P.r i))).const_mul (P.w i*P.r i^n)
  refine hd.congr_deriv ?_
  rw [termD,iteratedDeriv_succ,pow_succ]
  ring

lemma moment_derivatives (hp : P.Strip) (n : ℕ) :
    iteratedDeriv n P.oscillation = fun t => ∑' i, P.termD n i t := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero,termD,pow_zero,mul_one]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    exact (hasDerivAt_tsum (P.moments_sum hp (n+1)) (P.termD_deriv n)
      (P.termD_bound (n+1)) ((P.moments_sum hp n).of_norm_bounded (fun i =>
        P.termD_bound n i 0)) t).deriv

lemma moment_even (hp : P.Strip) (n : ℕ) :
    iteratedDeriv (2*n) P.oscillation 0 = (-1:ℝ)^n*P.logMoment (2*n) := by
  rw [P.moment_derivatives hp,logMoment,←tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [termD,Real.iteratedDeriv_even_cos,mul_zero,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,
    Pi.one_apply,Real.cos_zero]
  ring

lemma moment_odd (hp : P.Strip) (n : ℕ) :
    iteratedDeriv (2*n+1) P.oscillation 0 = 0 := by
  rw [P.moment_derivatives hp]
  simp [termD]

end Mixture

lemma analytic_deriv_witness (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (hne : f ≠ g) : ∃ n, iteratedDeriv n (f-g) 0 ≠ 0 := by
  by_contra! he
  have ha : AnalyticAt ℝ (f-g) 0 := (hf 0 trivial).sub (hg 0 trivial)
  have hm : analyticOrderAt (f-g) 0 = ⊤ := by
    exact ENat.eq_top_iff_forall_ge.mpr fun n => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr
      fun i _ => he i
  exact hne (hf.eq_of_eventuallyEq hg ((analyticOrderAt_eq_top.mp hm).mono
    fun _ hx => sub_eq_zero.mp hx))


end MMSE
