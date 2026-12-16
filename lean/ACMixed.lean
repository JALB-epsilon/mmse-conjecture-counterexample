import ACDeriv

/-! # Mixed derivatives of the tilted moments -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Spectrum

variable {p q : Triple ℝ} (A : Spectrum p) (B : Spectrum q)


open Jets

private lemma const_exp (c a : ℂ) (n : ℕ) :
    iteratedDeriv n (fun x => c * Complex.exp (a*x)) 0 = c*a^n := by
  have h : AnalyticAt ℂ (fun x => Complex.exp (a*x)) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp
  rw [iteratedDeriv_const_mul c h.contDiffAt,iteratedDeriv_cexp_const_mul]
  simp

private lemma first_direction (h k : ℕ) :
    diffS (A.moment h) k = fun z =>
      ∑ x ∈ A.S, ((p.w x:ℂ) * (x:ℂ)^h * (-(x:ℂ)^2/2)^k) * Complex.exp (x*z) := by
  funext z
  let c (x : ℝ) := (p.w x:ℂ) * (x:ℂ)^h * Complex.exp (x*z)
  let a (x : ℝ) := -(x:ℂ)^2/2
  have he : (fun s => A.moment h s z) =
      fun s => ∑ x ∈ A.S, c x * Complex.exp (a x*s) := by
    funext s
    unfold moment c a
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hh (x : ℝ) : AnalyticAt ℂ (fun s => c x * Complex.exp (a x*s)) 0 :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp
  rw [diffS,he,iteratedDeriv_fun_sum (fun x _ => (hh x).contDiffAt)]
  apply Finset.sum_congr rfl
  intro x _
  rw [const_exp]
  unfold c a
  ring

lemma mixed_moment (h k l : ℕ) :
    mixed (A.moment h) k l = A.raw (2*k+l+h) := by
  let c (x : ℝ) := (p.w x:ℂ)*(x:ℂ)^h * (-(x:ℂ)^2/2)^k
  have hh (x : ℝ) : AnalyticAt ℂ (fun z => c x * Complex.exp (x*z)) 0 :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp
  rw [mixed,A.first_direction]
  change (-2:ℂ)^k * iteratedDeriv l (fun z => ∑ x ∈ A.S, c x * Complex.exp (x*z)) 0 = _
  rw [iteratedDeriv_fun_sum (fun x _ => (hh x).contDiffAt),Finset.mul_sum,raw]
  apply Finset.sum_congr rfl
  intro x _
  rw [const_exp]
  unfold c
  rw [pow_add,pow_add,pow_mul]
  have he : (-2:ℂ)^k * (-(x:ℂ)^2/2)^k = ((x:ℂ)^2)^k := by
    rw [← mul_pow]
    congr 1
    ring
  linear_combination ((p.w x:ℂ)*(x:ℂ)^h*(x:ℂ)^l)*he

lemma ratio_identity (k l : ℕ) :
    mixed (fun s z => A.moment 0 s z * A.ratio s z) k l = mixed (A.moment 1) k l := by
  apply mixed_congr
  have hn : Function.uncurry (A.moment 0) (0,0) ≠ 0 := by
    exact A.moment_total.trans_ne one_ne_zero
  filter_upwards [(A.analytic_moment 0 0 0).continuousAt.eventually_ne hn] with ⟨s,z⟩ h
  exact mul_div_cancel₀ (A.moment 1 s z) h


end Spectrum

end Three

end MMSE
