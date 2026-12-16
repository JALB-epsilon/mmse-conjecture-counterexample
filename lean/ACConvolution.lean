import ACMixed

/-! # The integer recurrence computes the mixed derivatives of the posterior risk -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Spectrum

variable {p q : Triple ℝ} (A : Spectrum p) (B : Spectrum q)


open Jets

def scaledRatio (k l : ℕ) := (D:ℂ)^(2*k+l+1) * mixed A.ratio k l

private lemma omit_origin (a k l : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (l+1),
      if a+i+j = 0 then 0 else f i j) =
    (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (l+1), f i j) -
      (if a = 0 then f 0 0 else 0) := by
  have he (i j : ℕ) :
      (if a+i+j = 0 then 0 else f i j) =
      f i j - (if i = 0 then (if j = 0 then (if a = 0 then f 0 0 else 0) else 0) else 0) := by
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        by_cases ha : a = 0 <;> simp [ha]
      simp [hj]
    simp [hi]
  simp only [he,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro i _ hi
  simp [hi]

lemma product_identity (a k l : ℕ) (ha : a ≤ 1) (hl : 2*k+l ≤ 16) :
    Table.product p.scaled A.scaledRatio a k l =
      (D:ℂ)^(2*k+l+a+1) * mixed (fun s z => A.moment a s z * A.ratio s z) k l -
      (if a = 0 then A.scaledRatio k l else 0) := by
  simp only [Table.product,Table.total_eq_sum]
  rw [omit_origin,mixed_mul (A.analytic_moment a 0 0) A.analytic_ratio,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [A.mixed_moment,A.raw_moments (show a+2*i+j ≤ 18 by omega),scaledRatio,zsmul_eq_mul]
    push_cast
    rw [show a+2*i+j = 2*i+j+a by omega,
      show 2*k+l+a+1 = (2*i+j+a)+(2*(k-i)+(l-j)+1) by omega,pow_add]
    ring
  by_cases h : a = 0
  · subst a
    have hm : Table.moments p.scaled 0 = 1 := by rw [Table.moments_apply _ (by decide)]; rfl
    simp [hm]
  simp [h]

lemma ratios_eq {k l : ℕ} (hl : 2*k+l ≤ 16) :
    Table.ratios p.scaled k l = A.scaledRatio k l := by
  refine Table.ratios_unique (fun i j h => ?_) hl
  rw [A.product_identity 0 i j (by decide) h,A.ratio_identity,A.mixed_moment,
    A.raw_moments (show 2*i+j+1 ≤ 18 by omega),if_pos rfl,Nat.add_zero]
  ring

lemma loss_eq {k l : ℕ} (hl : 2*k+l ≤ 16) :
    Table.loss p.scaled k l = (D:ℂ)^(2*k+l+2) * mixed A.cost k l := by
  have he : Table.product p.scaled (Table.ratios p.scaled) 1 k l =
      Table.product p.scaled A.scaledRatio 1 k l :=
    Table.product_congr (fun i hi j hj _ => A.ratios_eq (by omega))
  rw [Table.loss,he,A.product_identity 1 k l (by decide) hl,if_neg one_ne_zero,
    A.raw_moments (show 2*k+l+2 ≤ 18 by omega),sub_zero]
  unfold cost
  have hm : Analytic (fun s z => A.moment 1 s z * A.ratio s z) :=
    (A.analytic_moment 1 0 0).mul A.analytic_ratio
  rw [mixed_sub (A.analytic_moment 2 0 0) hm,A.mixed_moment,mul_sub]


end Spectrum

end Three

end MMSE
