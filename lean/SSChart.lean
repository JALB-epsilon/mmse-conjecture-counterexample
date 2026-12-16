import SSDiscrete
import SCProjection

/-! # Positive-weight charts with one site fixed -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Sampling

variable {n m k D : ℕ} {ι : Type*} [Fintype ι] {w x : ι → ℝ}
  {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open scoped ContDiff

abbrev Param (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

def weight (p : Param n) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) (1 - ∑ i, p.1 i) p.1

def site (p : Param n) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) 0 p.2

def domain (n : ℕ) := {p : Param n | ∀ i, 0 < weight p i}

def read (p : Param n) := eval (weight p) (site p)

lemma total (p : Param n) : ∑ i, weight p i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [weight]

lemma weight_smooth (i : Fin (n+1)) : ContDiff ℝ ∞ (fun p : Param n => weight p i) := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [weight,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

lemma site_smooth (i : Fin (n+1)) : ContDiff ℝ ∞ (fun p : Param n => site p i) := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [site,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

lemma domain_open : IsOpen (domain n) := by
  simp only [domain,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (weight_smooth i).continuous

lemma analytic {p : Param n} (hp : p ∈ domain n) : AnalyticOnNhd ℝ (read p) (Ioi 0) :=
  fun _ hs => eval_analytic hp (total p) _ hs

lemma chart (hf : μ.support.Finite) (hn : μ.support.ncard ≤ n+1) :
    ∃ p ∈ domain n, read p = mmse μ := by
  obtain ⟨w,x,hw,ht,hx,he⟩ := represent hf hn
  let p : Param n := (fun i => w i.succ, fun i => x i.succ)
  have hw' : weight p = w := by
    rw [Fin.sum_univ_succ] at ht
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [weight,p,Fin.cons_zero]
      linarith
    · simp [weight,p]
  have hx' : site p = x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [site,p,hx]
  exact ⟨p, by simpa only [domain,mem_setOf_eq,hw'] using hw,
    by rw [read,hw',hx',he]⟩

lemma rank : Module.finrank ℝ (Param n) = 2*n := by
  rw [Module.finrank_prod,Module.finrank_fin_fun,two_mul]

lemma distinct (hμ : μ.support.Finite) (hν : ν.support.Finite) (hne : ¬congruent μ ν) :
    ∃ s > 0, mmse μ s ≠ mmse ν s := by
  by_contra! h
  apply hne
  apply finite_law_infinite hμ hν
  exact (Set.Ioi_infinite (0:ℝ)).mono fun s hs => ⟨hs,h s hs⟩


end Sampling

end MMSE
