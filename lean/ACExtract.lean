import ACGaussian

/-! # Extraction of the first nonzero coefficient of the MMSE difference -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Spectrum

variable {p q : Triple ℝ} (A : Spectrum p) (B : Spectrum q)


open Jets

lemma computed {n : ℕ} (hn : n ≤ 8) :
    Table.integrated p.scaled n - Table.integrated q.scaled n =
      (weight n:ℂ) * A.coefficient B n := by
  obtain ⟨U,H⟩ := A.region B
  calc
    _ = (D:ℂ)^(2*n+2) * (∑ i ∈ Finset.range (n+1),
        (-1:ℂ)^i * n.choose i * mixed (A.diff B) i (2*(n-i))) := by
      rw [Table.integrated,Table.integrated,Table.total_eq_sum,Table.total_eq_sum,
        ← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hv : 2*i+2*(n-i) ≤ 16 := by omega
      rw [A.loss_eq hv,B.loss_eq hv,show 2*i+2*(n-i)+2 = 2*n+2 by omega]
      unfold diff
      rw [mixed_sub A.analytic_cost B.analytic_cost,zsmul_eq_mul,zsmul_eq_mul]
      push_cast
      ring
    _ = _ := by
      rw [gaussian_formula H,weight,coefficient]
      push_cast
      ring

lemma measured {c : ℝ} (h : ∀ i < 8, Table.integrated p.scaled i =
    Table.integrated q.scaled i)
    (hc : Table.integrated p.scaled 8 - Table.integrated q.scaled 8 =
      (weight 8:ℂ)*c) :
    Tendsto (fun s : ℝ => (mmse A.law s - mmse B.law s)/s^8) (𝓝[>] 0) (𝓝 c) := by
  apply A.limit B
  · intro i hi
    have hn : (weight i:ℂ) ≠ 0 := by exact_mod_cast (weight_pos i).ne'
    apply mul_left_cancel₀ hn
    rw [← A.computed B hi.le,h i hi,mul_zero,sub_self]
  have hn : (weight 8:ℂ) ≠ 0 := by exact_mod_cast (weight_pos 8).ne'
  apply mul_left_cancel₀ hn
  rw [← A.computed B (le_refl 8),hc]


end Spectrum

end Three

end MMSE
