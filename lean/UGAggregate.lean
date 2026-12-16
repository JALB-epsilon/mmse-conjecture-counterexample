import UGSetup
import ULWeights

/-! # Sums of clouds and their moments -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}

open CloudLimit

variable {ι : Type*} [Fintype ι] [Nonempty ι] {H J : ι → Cloud}

omit [Nonempty ι] in
private lemma member_le (H : ι → Cloud) (i : ι) (x : ℝ) :
    (H i).w x ≤ ∑ j, (H j).w x :=
  Finset.single_le_sum (f := fun j => (H j).w x)
    (fun _ _ => stage_nonneg _ _) (Finset.mem_univ i)

/-- The sum of a nonempty finite family of clouds, with weights added at coincidences. -/
def combine (H : ι → Cloud) : Cloud where
  S := Finset.univ.biUnion (fun i => (H i).S)
  w := fun x => ∑ i, (H i).w x
  nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x,hx⟩ := (H i).nonempty
    exact ⟨x,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩⟩
  pos := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact ((H i).pos x hi).trans_le (member_le H i x)
  off := by
    intro x hx
    exact Finset.sum_eq_zero (fun i hi => (H i).off x
      (fun h => hx (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)))

lemma combine_groups (H : ι → Cloud) :
    (combine H).Groups Finset.univ H := fun _ => rfl

lemma combine_mem {x : ℝ} : x ∈ (combine H).S ↔ ∃ i, x ∈ (H i).S := by
  simp [combine]

lemma combine_extends (H : ι → Cloud) (i : ι) : (H i).Extends (combine H) :=
  member_le H i

lemma combine_sum (H : ι → Cloud) (f : ℝ → ℝ) :
    (∑ x ∈ (combine H).S, (combine H).w x * f x) =
      ∑ i, ∑ x ∈ (H i).S, (H i).w x * f x := by
  simp only [combine_groups H _,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  apply Finset.sum_subset (fun x hx => combine_mem.mpr ⟨i,hx⟩)
  intro x _ hx
  rw [(H i).off x hx,zero_mul]

lemma combine_total (H : ι → Cloud) : (combine H).total = ∑ i, (H i).total := by
  simpa only [mul_one,Cloud.total] using combine_sum H (fun _ => 1)

lemma combine_moment (H : ι → Cloud) (k : ℕ) :
    (combine H).moment k = ∑ i, (H i).moment k := combine_sum H (fun x => x^k)

lemma combine_match (a : ι → ℝ) (h : ∀ i, (H i).Matched (J i) (a i) d m)
    (k : ℕ) (hk : k < m) :
    (combine H).moment k = (combine J).moment k := by
  rw [combine_moment,combine_moment]
  exact Finset.sum_congr rfl (fun i _ => (h i).moments k hk)

lemma combine_controlled (h : ∀ i, (H i).Controlled a) (ht : (combine H).total ≤ 2) :
    (combine H).Controlled a := by
  refine ⟨ht,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := combine_mem.mp hx
  exact ((h i).floor x hi).trans (combine_extends H i x)

def Separate (H : ι → Cloud) (D : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ (H i).S, ∀ y ∈ (H j).S, D ≤ |x-y|

lemma combine_spaced (h : ∀ i, (H i).Spaced a) (hd : a ≤ d) (hs : Separate H d) :
    (combine H).Spaced a := by
  intro x hx y hy hne
  obtain ⟨i,hi⟩ := combine_mem.mp hx
  obtain ⟨j,hj⟩ := combine_mem.mp hy
  by_cases he : i = j
  · subst j
    exact h i x hi y hj hne
  exact hd.trans (hs i j he x hi y hj)

lemma combine_weight (hs : Separate H d) (hd : 0 < d) {i : ι} (hx : x ∈ (H i).S) :
    (combine H).w x = (H i).w x := by
  classical
  rw [combine_groups H x]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji => ?_
  refine (H j).off x fun hj => ?_
  have hh := hs j i hji x hj x hx
  rw [sub_self,abs_zero] at hh
  exact hd.not_ge hh

lemma square_le (P : Cloud) (h : ∀ x ∈ P.S, |x| ≤ d) :
    P.moment 2 ≤ P.total * d^2 := by
  rw [Cloud.moment,Cloud.total,Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (P.pos x hx).le
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (h x hx) 2

end Placement

end Inverse

end MMSE
