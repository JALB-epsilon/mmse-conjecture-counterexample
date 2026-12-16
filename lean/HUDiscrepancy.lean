import HUExpression

/-! # Dependence of the Gaussian coefficients on the model parameters -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Low Low.Primitive

namespace Uniform

private lemma coeff_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    coeff (fun z => f z - g z) 0 j = coeff f 0 j - coeff g 0 j := by
  simp only [coeff, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, mul_sub]

/-- Division of the analytic difference by z shifts each Taylor coefficient by one.
The subtraction affects only the constant term. -/
private lemma coeff_prim_succ (A B : Model) (n j : ℕ) :
    coeff (prim (error A B) (n+1)) 0 j =
      (((j+1:ℕ):ℂ)+1) * coeff (prim (error A B) n) 0 (j+1+1)
        - coeff (layer (error A B) n) 0 (j+1) := by
  obtain ⟨U,H⟩ := error_region A B
  let f := fun z => deriv (prim (error A B) n) z - layer (error A B) n z
  have hf : AnalyticAt ℂ (deriv (prim (error A B) n)) 0 := (H.prim_analytic H.zero n).deriv
  have hg := layer_analytic (H.analytic _ H.zero) n
  have he : (fun z => z * prim (error A B) (n+1) z) = fun z => f z - f 0 := by
    funext z
    simpa only [prim,sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z
  have h := coeff_mul_id (H.prim_analytic H.zero (n+1)) j
  rw [he,coeff_sub (show AnalyticAt ℂ f 0 from hf.sub hg) analyticAt_const,
    zero_mul,zero_add] at h
  have hc : coeff (fun _ => f 0) 0 (j+1) = 0 := by
    simp [coeff,iteratedDeriv_const]
  rw [hc,sub_zero] at h
  rw [← h,coeff_deriv]
  exact coeff_sub hf hg (j+1)

variable {P : Type*} {R : Subalgebra ℂ (P → ℂ)} {A B : P → Model}

private lemma prim_mem (he : Expr R (fun p => error (A p) (B p))) (n j : ℕ) :
    (fun p => coeff (prim (error (A p) (B p)) n) 0 j) ∈ R := by
  induction n generalizing j with
  | zero =>
    simpa only [prim,coeff,iteratedDeriv_const,ite_self,mul_zero] using const_mem R 0
  | succ n ih =>
    simp only [coeff_prim_succ]
    exact R.sub_mem (R.mul_mem (const_mem R _) (ih (j+1+1))) (he.mixed n (j+1))

theorem discrepancy_mem (he : Expr R (fun p => error (A p) (B p))) (n : ℕ) :
    (fun p => discrepancy (A p) (B p) n) ∈ R := by
  have h₁ := he.mixed n 0
  have h₂ := prim_mem he n 1
  simp only [coeff_zero] at h₁
  simp only [coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,inv_one,one_mul] at h₂
  simp only [discrepancy,div_eq_mul_inv]
  exact R.mul_mem (R.sub_mem h₁ h₂) (const_mem R _)

end Uniform

end MMSE
