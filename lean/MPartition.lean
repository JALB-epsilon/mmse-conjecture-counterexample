import MRuns

/-! # The countable partition into maximal arithmetic runs -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d δ a b h t u : ℝ} {n m i j k : ℕ}

namespace Runs
variable (J : Runs μ d δ)
include J

open scoped Classical

def size (z : Start μ d) := Nat.find (J.no_ray z.property.1 (Or.inl rfl))
def sites (z : Start μ d) := grid z.val d (J.size z)

lemma inside (z : Start μ d) (hi : i < J.size z) : z.val+i*d ∈ μ.support :=
  not_not.mp (Nat.find_min (J.no_ray z.property.1 (Or.inl rfl)) hi)

lemma outside (z : Start μ d) : z.val+J.size z*d ∉ μ.support :=
  Nat.find_spec (J.no_ray z.property.1 (Or.inl rfl))

lemma size_pos (z : Start μ d) : 0 < J.size z := by
  by_contra! hn
  have hh := J.outside z
  rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul,add_zero] at hh
  exact hh z.property.1

lemma nonempty (z : Start μ d) : (J.sites z).Nonempty :=
  ⟨z.val,grid_first _ _ (J.size_pos z)⟩

lemma subset (z : Start μ d) (hx : x ∈ J.sites z) : x ∈ μ.support := by
  obtain ⟨i,hi,rfl⟩ := grid_mem.mp hx
  exact J.inside z hi

lemma uniform (z : Start μ d) (hx : x ∈ J.sites z) : mass μ x = mass μ z.val := by
  obtain ⟨i,hi,rfl⟩ := grid_mem.mp hx
  clear hx
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : i < J.size z := by omega
    refine (J.step (J.inside z hh) (J.inside z hi) (Or.inl ?_)).trans (ih hh)
    rw [Nat.cast_succ]
    ring

lemma locate (hx : x ∈ μ.support) : ∃ z : Start μ d, x ∈ J.sites z := by
  have hg := J.no_ray hx (Or.inr rfl)
  have hh : 0 < Nat.find hg := by
    by_contra! h
    have hh := Nat.find_spec hg
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul,add_zero] at hh
    exact hh hx
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hs (j : ℕ) (hj : j ≤ i) : x+j*(-d) ∈ μ.support :=
    not_not.mp (Nat.find_min hg (show j < Nat.find hg by omega))
  have ht : x+i*(-d)-d ∉ μ.support := by
    have h := Nat.find_spec hg
    rw [hi,Nat.cast_succ,show x+((i:ℝ)+1)*(-d) = x+i*(-d)-d by ring] at h
    exact h
  let z : Start μ d := ⟨x+i*(-d),hs i le_rfl,ht⟩
  refine ⟨z,grid_mem.mpr ⟨i,?_,by change x = x+i*(-d)+i*d;ring⟩⟩
  by_contra! h
  have hv := hs (i-J.size z) (Nat.sub_le _ _)
  rw [Nat.cast_sub h,show x+((i:ℝ)-J.size z)*(-d) = z.val+J.size z*d by
    change _ = x+i*(-d)+J.size z*d
    ring] at hv
  exact J.outside z hv

lemma cover : (⋃ z : Start μ d, (J.sites z : Set ℝ)) = μ.support := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨z,h⟩ => J.subset z h,J.locate⟩

lemma separated {z u : Start μ d} (h : z.val < u.val) :
    z.val+J.size z*d ≤ u.val := by
  have ha (n : ℕ) (hn : n ≤ J.size z) : z.val+n*d ≤ u.val := by
    induction n with
    | zero => simpa using h.le
    | succ n ih =>
      have ht := ih (by omega)
      have hv : z.val+n*d < u.val := by
        refine lt_of_le_of_ne ht ?_
        intro he
        cases n with
        | zero => exact h.ne (by simpa using he)
        | succ k =>
          have hh := J.inside z (i:=k) (by omega)
          rw [Nat.cast_succ] at he
          apply u.property.2
          rwa [show u.val-d = z.val+k*d by linarith]
      have hf := J.sep _ (J.inside z (i:=n) hn) _ u.property.1 hv
      rw [Nat.cast_succ]
      linarith
  exact ha _ le_rfl

lemma pairwise : Pairwise (Function.onFun Disjoint
    (fun z : Start μ d => (J.sites z : Set ℝ))) := by
  intro z u h
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨ha,hb⟩ := grid_bounds J.pos hx
  obtain ⟨hc,hf⟩ := grid_bounds J.pos hx'
  rcases lt_or_gt_of_ne (show z.val ≠ u.val from fun e => h (Subtype.ext e)) with h|h
  · exact hb.not_ge ((J.separated h).trans hc)
  exact hf.not_ge ((J.separated h).trans ha)
end Runs


end MMSE
