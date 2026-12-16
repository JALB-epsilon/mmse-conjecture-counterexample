import USetup

/-! # Coordinate limits of increasing finite clouds -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace CloudLimit

variable {P Q : ℕ → Cloud} {C M β x ε s y : ℝ} {v f : ℝ → ℝ}

structure Bounds (P : ℕ → Cloud) (C : ℝ) : Prop where
  grows : ∀ n, (P n).Extends (P (n+1))
  mass : ∀ n, (P n).total ≤ C
  square : ∀ n, (P n).moment 2 ≤ C

def weight (P : ℕ → Cloud) (x : ℝ) := ⨆ n, (P n).w x

def total (P : ℕ → Cloud) := ∑' x, weight P x

lemma stage_nonneg (A : Cloud) (x : ℝ) : 0 ≤ A.w x := by
  by_cases h : x ∈ A.S
  · exact (A.pos x h).le
  exact (A.off x h).symm.le

lemma stage_bound (A : Cloud) (x : ℝ) : A.w x ≤ A.total := by
  by_cases h : x ∈ A.S
  · exact Finset.single_le_sum (f := A.w) (fun i _ => stage_nonneg A i) h
  rw [A.off x h]
  exact Finset.sum_nonneg (fun i _ => stage_nonneg A i)

lemma Bounds.bdd (h : Bounds P C) (x : ℝ) :
    BddAbove (range fun n => (P n).w x) := by
  refine ⟨C,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (stage_bound (P n) x).trans (h.mass n)

lemma Bounds.le (h : Bounds P C) (n : ℕ) (x : ℝ) : (P n).w x ≤ weight P x :=
  le_ciSup (h.bdd x) n

lemma Bounds.nn (h : Bounds P C) (x : ℝ) : 0 ≤ weight P x :=
  (stage_nonneg (P 0) x).trans (h.le 0 x)

lemma Bounds.point (h : Bounds P C) (x : ℝ) :
    Tendsto (fun n => (P n).w x) atTop (𝓝 (weight P x)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => h.grows n x)) (h.bdd x)

lemma stage_partial (A : Cloud) (hf : ∀ x, 0 ≤ f x) (S : Finset ℝ) :
    ∑ x ∈ S, A.w x * f x ≤ ∑ x ∈ A.S, A.w x * f x := by
  have hs : HasSum (fun x => A.w x * f x) (∑ x ∈ A.S, A.w x * f x) :=
    hasSum_sum_of_ne_finset_zero (fun x hx => by rw [A.off x hx, zero_mul])
  exact (hs.summable.sum_le_tsum S
    (fun i _ => mul_nonneg (stage_nonneg A i) (hf i))).trans_eq hs.tsum_eq

lemma Bounds.weighted (h : Bounds P C) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ n, ∑ x ∈ (P n).S, (P n).w x * f x ≤ M) :
    Summable (fun x => weight P x * f x) := by
  apply summable_of_sum_le (c := M) (fun x => mul_nonneg (h.nn x) (hf x))
  intro S
  have ht : Tendsto (fun n => ∑ x ∈ S, (P n).w x * f x) atTop
      (𝓝 (∑ x ∈ S, weight P x * f x)) :=
    tendsto_finset_sum S (fun x _ => (h.point x).mul_const _)
  exact le_of_tendsto ht (Eventually.of_forall fun n => (stage_partial (P n) hf S).trans (hb n))

lemma Bounds.summable (h : Bounds P C) : Summable (weight P) := by
  simpa using h.weighted (f := fun _ => 1) (M := C) (fun _ => zero_le_one)
    (by simpa [Cloud.total] using h.mass)

lemma Bounds.sq_sum (h : Bounds P C) : Summable (fun x => weight P x * x^2) :=
  h.weighted (fun x => sq_nonneg x) h.square

lemma Bounds.total_pos (h : Bounds P C) : 0 < total P := by
  obtain ⟨x,hx⟩ := (P 0).nonempty
  exact h.summable.tsum_pos h.nn x (((P 0).pos x hx).trans_le (h.le 0 x))

/-- Stage integrals converge for every absolutely summable limiting weighted observable. -/
lemma Bounds.weighted_tendsto (h : Bounds P C)
    (hs : HasSum (fun x => β * weight P x * f x) M) :
    Tendsto (fun n => β * ∑ x ∈ (P n).S, (P n).w x * f x) atTop (𝓝 M) := by
  let F := fun n x => β * (P n).w x * f x
  have ht (x : ℝ) : Tendsto (fun n => F n x) atTop (𝓝 (β * weight P x * f x)) :=
    ((h.point x).const_mul β).mul_const _
  have hb (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ ‖β * weight P x * f x‖ := by
    unfold F
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (stage_nonneg (P n) x), Real.norm_of_nonneg (h.nn x)]
    gcongr
    exact h.le n x
  have ht' := tendsto_tsum_of_dominated_convergence hs.summable.norm ht
    (Eventually.of_forall hb)
  rw [hs.tsum_eq] at ht'
  refine ht'.congr' <| Eventually.of_forall fun n => ?_
  dsimp only
  rw [tsum_eq_sum (s := (P n).S) (fun x hx => by simp [F,(P n).off x hx]),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

lemma Bounds.total_limit (h : Bounds P C) :
    Tendsto (fun n => (P n).total) atTop (𝓝 (total P)) := by
  simpa [Cloud.total] using
    h.weighted_tendsto (β := 1) (f := fun _ => 1) (M := total P)
      (by simpa [total] using h.summable.hasSum)

end CloudLimit

end Inverse

end MMSE
