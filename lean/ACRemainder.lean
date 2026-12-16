import ACPolynomial

/-! # The primitive recursion for the Taylor remainder -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Spectrum

variable {p q : Triple ℝ} (A : Spectrum p) (B : Spectrum q)


open Low Low.Primitive Jets

def remainder (s z : ℂ) := A.cost s z - p.cpoly s

lemma remainder_region : ∃ U, Region A.remainder U := by
  let V := {z : ℂ | AnalyticAt ℂ (Function.uncurry A.remainder) (0,z)}
  have ho : IsOpen V := (isOpen_analyticAt ℂ (Function.uncurry A.remainder)).preimage
    (show Continuous (fun z : ℂ => ((0:ℂ),z)) from continuous_const.prodMk continuous_id)
  exact ⟨V,ho,A.analytic_cost.sub p.poly_analytic,fun _ h => h⟩

private lemma poly_diagonal (p : Triple ℝ) {n : ℕ} (hn : n ≤ 8) :
    (∑ i ∈ Finset.range (n+1), (-1:ℂ)^i * n.choose i *
      mixed (fun s _ => p.cpoly s) i (2*(n-i))) = 2^n * n.factorial * (p.term n:ℂ) := by
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self _)),
    p.poly_mixed hn,Nat.sub_self,mul_zero,if_pos rfl,Nat.choose_self,Nat.cast_one,mul_one]
  · calc
      _ = ((-1:ℂ)^n * (-2)^n) * n.factorial * p.term n := by ring
      _ = _ := by rw [← mul_pow,show (-1:ℂ)*(-2)=2 by norm_num]
  intro i hi hne
  have hi' : i < n := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
  rw [p.poly_mixed (hi'.le.trans hn),if_neg (by omega),mul_zero]

lemma cost_diagonal {n : ℕ} (hn : n ≤ 8) :
    (∑ i ∈ Finset.range (n+1), (-1:ℂ)^i * n.choose i * mixed A.cost i (2*(n-i))) =
      2^n * n.factorial * (p.term n:ℂ) := by
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast D_pos.ne'
  apply mul_left_cancel₀ (pow_ne_zero (2*n+2) hd)
  calc
    _ = Table.integrated p.scaled n := by
      rw [Table.integrated,Table.total_eq_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hv : 2*i+2*(n-i) ≤ 16 := by omega
      rw [A.loss_eq hv,show 2*i+2*(n-i)+2 = 2*n+2 by omega,zsmul_eq_mul]
      push_cast
      ring
    _ = _ := by rw [p.term_complex,weight]; push_cast; ring

lemma regular_remainder {U : Set ℂ} (H : Region A.remainder U)
    (n : ℕ) (hn : n ≤ 8) : Low.Primitive.Regular A.remainder n := by
  have he : (∑ i ∈ Finset.range (n+1),
      (-1:ℂ)^i * n.choose i * mixed A.remainder i (2*(n-i))) = 0 := by
    unfold remainder
    simp only [mixed_sub A.analytic_cost p.poly_analytic,mul_sub,Finset.sum_sub_distrib]
    rw [A.cost_diagonal hn,poly_diagonal p hn,sub_self]
  rw [gaussian_formula H] at he
  have h0 : (2:ℂ)^n * n.factorial ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (by exact_mod_cast n.factorial_ne_zero)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h0)).symm

lemma integrated_remainder :
    ∃ d > 0, Tendsto (fun s : ℝ =>
      localIntegral A.remainder d s / (s:ℂ)^8 / (√s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U,H⟩ := A.remainder_region
  obtain ⟨d,hd,_,hU,C,hC,h⟩ := H.disk H.zero
  have ht := h.order_limit hd hC H hU (n:=8) (fun i hi => A.regular_remainder H i hi.le)
  have hh := A.regular_remainder H 8 le_rfl
  rw [Low.Primitive.Regular] at hh
  rw [hh,sub_self,mul_zero] at ht
  exact ⟨d,hd,ht⟩


end Spectrum

end Three

end MMSE
