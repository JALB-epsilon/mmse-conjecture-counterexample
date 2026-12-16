import NRResidual
import NDDimension

/-! # The mass at the smallest component variance -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace Mix

variable {m n : ℕ} (A : Mix m) (B : Mix n) {a : ℝ≥0}

/-- The smallest component variance. -/
def minVariance : ℝ≥0 :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr A.nonempty) A.b

/-- The total weight at a specified component variance, allowing ties. -/
def varianceMass (a : ℝ≥0) : ℝ :=
  ∑ i, if A.b i = a then A.w i else 0

lemma minVariance_le (i : Fin m) : A.minVariance ≤ A.b i :=
  Finset.inf'_le A.b (Finset.mem_univ i)

lemma minVariance_attained : ∃ i, A.b i = A.minVariance := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr A.nonempty) A.b
  exact ⟨i,hi.symm⟩

lemma minVariance_eq (ha : ∀ i, A.b i = a) : A.minVariance = a := by
  obtain ⟨i,hi⟩ := A.minVariance_attained
  exact hi.symm.trans (ha i)

lemma varianceMass_pos : 0 < A.varianceMass A.minVariance := by
  obtain ⟨i,hi⟩ := A.minVariance_attained
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · split_ifs
    · exact (A.pos j).le
    · exact le_rfl
  simpa [hi] using A.pos i

lemma varianceMass_zero (ha : a < A.minVariance) : A.varianceMass a = 0 := by
  refine Finset.sum_eq_zero fun i _ => if_neg ?_
  exact (ha.trans_le (A.minVariance_le i)).ne'

lemma varianceMass_eq_one : A.varianceMass a = 1 ↔ ∀ i, A.b i = a := by
  constructor
  · intro he i
    have hm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        (if A.b j = a then A.w j else 0) ≤ A.w j := by
      intro j _
      split_ifs
      · exact le_rfl
      · exact (A.pos j).le
    have hi := (Finset.sum_eq_sum_iff_of_le hm).mp (he.trans A.total.symm) i (Finset.mem_univ _)
    by_contra hh
    rw [if_neg hh] at hi
    exact (A.pos i).ne hi
  intro ha
  simp [varianceMass, ha, A.total]

lemma residual_dimension (ha : ∀ i, a ≤ A.b i) :
    Tendsto (fun s => s * mmse (A.residual a).law s) atTop (𝓝 (1 - A.varianceMass a)) := by
  have he : 1 - A.varianceMass a =
      ∑ i, if (A.residual a).b i = 0 then 0 else (A.residual a).w i := by
    rw [← A.total, varianceMass, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : A.b i - a = 0 ↔ A.b i = a :=
      tsub_eq_zero_iff_le.trans ⟨fun h => le_antisymm h (ha i), le_of_eq⟩
    simp only [residual, hi]
    split_ifs <;> simp
  rw [he]
  exact (A.residual a).dimension

end Mix

end SamplingLaw

end MMSE
