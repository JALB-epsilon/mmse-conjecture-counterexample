import HPLLeading
import Mathlib.RingTheory.Adjoin.FG

/-! # Mixed Taylor coefficients in a parameter algebra -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Low Low.Primitive

namespace Uniform

variable {P : Type*} {R : Subalgebra ℂ (P → ℂ)}
  {f g : P → ℂ → ℂ → ℂ}

/-- Analytic expressions with coefficients in R. Inversion is restricted to families
whose value at the common origin is one. -/
inductive Expr (R : Subalgebra ℂ (P → ℂ)) : (P → ℂ → ℂ → ℂ) → Prop where
  | fixed (a : P → ℂ) (ha : a ∈ R) : Expr R (fun p _ _ => a p)
  | exponential (a b : P → ℂ) (ha : a ∈ R) (hb : b ∈ R) :
      Expr R (fun p s z => Complex.exp (a p * s + b p * z))
  | add {f g} (hf : Expr R f) (hg : Expr R g) : Expr R (fun p s z => f p s z + g p s z)
  | mul {f g} (hf : Expr R f) (hg : Expr R g) : Expr R (fun p s z => f p s z * g p s z)
  | inv {f} (hf : Expr R f) (he : ∀ p, f p 0 0 = 1) : Expr R (fun p s z => (f p s z)⁻¹)

lemma const_mem (R : Subalgebra ℂ (P → ℂ)) (c : ℂ) : (fun _ : P => c) ∈ R :=
  R.algebraMap_mem c

lemma Expr.const (R : Subalgebra ℂ (P → ℂ)) (c : ℂ) : Expr R (fun _ _ _ => c) :=
  .fixed _ (const_mem R c)

lemma Expr.neg (hf : Expr R f) : Expr R (fun p s z => -f p s z) := by
  simpa only [neg_one_mul] using (Expr.const R (-1)).mul hf

lemma Expr.sub (hf : Expr R f) (hg : Expr R g) : Expr R (fun p s z => f p s z - g p s z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Expr.sq (hf : Expr R f) : Expr R (fun p s z => (f p s z)^2) := by
  simpa only [pow_two] using hf.mul hf

lemma Expr.div (hf : Expr R f) (hg : Expr R g) (he : ∀ p, g p 0 0 = 1) :
    Expr R (fun p s z => f p s z / g p s z) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv he)

lemma Expr.sum {ι : Type*} (S : Finset ι) (F : ι → P → ℂ → ℂ → ℂ)
    (h : ∀ i, Expr R (F i)) : Expr R (fun p s z => ∑ i ∈ S, F i p s z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Expr.const R 0
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma Expr.swap (hf : Expr R f) : Expr R (fun p s z => f p z s) := by
  induction hf with
  | fixed a ha => exact .fixed a ha
  | exponential a b ha hb => simpa only [add_comm] using Expr.exponential b a hb ha
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | inv _ he ih => exact ih.inv he

lemma Expr.reflect (hf : Expr R f) : Expr R (fun p s z => f p s (-z)) := by
  induction hf with
  | fixed a ha => exact .fixed a ha
  | exponential a b ha hb =>
    simpa only [Pi.neg_apply,neg_mul,mul_neg] using Expr.exponential a (-b) ha (R.neg_mem hb)
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | inv _ he ih => exact ih.inv (by simpa only [neg_zero] using he)

lemma Expr.eval (hf : Expr R f) : (fun p => f p 0 0) ∈ R := by
  induction hf with
  | fixed a ha => exact ha
  | exponential a b _ _ => simpa only [mul_zero,add_zero,Complex.exp_zero] using const_mem R 1
  | add _ _ ih jh => exact R.add_mem ih jh
  | mul _ _ ih jh => exact R.mul_mem ih jh
  | inv _ he ih => simp only [he,inv_one]; exact const_mem R 1

private lemma Expr.cont (hf : Expr R f) (p : P) :
    ContinuousAt (fun q : ℂ × ℂ => f p q.2 q.1) (0,0) := by
  induction hf with
  | fixed a ha => exact continuousAt_const
  | exponential a b _ _ => fun_prop
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | @inv f _ he ih => exact ih.inv₀ (by change f p 0 0 ≠ 0; rw [he]; exact one_ne_zero)

/-- Local differentiation preserves the expression class. -/
private lemma Expr.partial_s (hf : Expr R f) :
    ∃ g, Expr R g ∧ ∀ p, ∀ᶠ z in 𝓝 (0:ℂ), ∀ᶠ s in 𝓝 (0:ℂ),
      HasDerivAt (fun u => f p u z) (g p s z) s := by
  induction hf with
  | fixed a ha =>
    exact ⟨_,Expr.const R 0,fun p => Eventually.of_forall fun _ => Eventually.of_forall
      fun s => hasDerivAt_const s (a p)⟩
  | exponential a b ha hb =>
    refine ⟨_,(Expr.exponential a b ha hb).mul (.fixed a ha),fun p =>
      Eventually.of_forall fun z => Eventually.of_forall fun s => ?_⟩
    simpa only [mul_one] using (((hasDerivAt_id' s).const_mul (a p)).add_const (b p*z)).cexp
  | add _ _ ih jh =>
    obtain ⟨_,h₁,d₁⟩ := ih
    obtain ⟨_,h₂,d₂⟩ := jh
    refine ⟨_,h₁.add h₂,fun p => ?_⟩
    filter_upwards [d₁ p,d₂ p] with z hz hz'
    filter_upwards [hz,hz'] with s hs hs'
    exact hs.fun_add hs'
  | mul hf hg ih jh =>
    obtain ⟨_,h₁,d₁⟩ := ih
    obtain ⟨_,h₂,d₂⟩ := jh
    refine ⟨_,(h₁.mul hg).add (hf.mul h₂),fun p => ?_⟩
    filter_upwards [d₁ p,d₂ p] with z hz hz'
    filter_upwards [hz,hz'] with s hs hs'
    exact hs.fun_mul hs'
  | @inv f hf he ih =>
    obtain ⟨g,hg,dg⟩ := ih
    refine ⟨_,hg.neg.mul (hf.inv he).sq,fun p => ?_⟩
    have hn : ∀ᶠ q : ℂ × ℂ in 𝓝 (0,0), f p q.2 q.1 ≠ 0 :=
      (hf.cont p).eventually_ne (by rw [he]; exact one_ne_zero)
    rw [nhds_prod_eq] at hn
    filter_upwards [dg p,hn.curry] with z hz hz'
    filter_upwards [hz,hz'] with s hs hs'
    simpa only [div_eq_mul_inv,inv_pow] using hs.fun_inv hs'

private lemma Expr.iterate_s (hf : Expr R f) (n : ℕ) :
    ∃ g, Expr R g ∧ ∀ p, ∀ᶠ z in 𝓝 (0:ℂ),
      iteratedDeriv n (fun u => f p u z) 0 = g p 0 z := by
  induction n generalizing f with
  | zero => exact ⟨f,hf,fun p => Eventually.of_forall (by simp)⟩
  | succ n ih =>
    obtain ⟨g,hg,dg⟩ := hf.partial_s
    obtain ⟨h,hh,dh⟩ := ih hg
    refine ⟨h,hh,fun p => ?_⟩
    filter_upwards [dg p,dh p] with z hz hz'
    have hfg : deriv (fun u => f p u z) =ᶠ[𝓝 0] fun u => g p u z :=
      hz.mono (fun _ hs => hs.deriv)
    rw [iteratedDeriv_succ',hfg.iteratedDeriv_eq n,hz']

/-- Each mixed Taylor coefficient at the origin belongs to the parameter algebra. -/
theorem Expr.mixed (hf : Expr R f) (n j : ℕ) :
    (fun p => coeff (layer (f p) n) 0 j) ∈ R := by
  obtain ⟨g,hg,dg⟩ := hf.iterate_s n
  have hg' := (Expr.const R (n.factorial:ℂ)⁻¹).mul hg
  obtain ⟨h,hh,dh⟩ := hg'.swap.iterate_s j
  have he : (fun p => coeff (layer (f p) n) 0 j) =
      (fun p => (j.factorial:ℂ)⁻¹ * h p 0 0) := by
    funext p
    have hfg : layer (f p) n =ᶠ[𝓝 0] fun z => (n.factorial:ℂ)⁻¹ * g p 0 z :=
      (dg p).mono (fun _ e => congrArg ((n.factorial:ℂ)⁻¹ * ·) e)
    rw [coeff,hfg.iteratedDeriv_eq j]
    exact congrArg ((j.factorial:ℂ)⁻¹ * ·) (dh p).self_of_nhds
  rw [he]
  exact R.mul_mem (const_mem _ _) hh.eval

end Uniform

end MMSE
