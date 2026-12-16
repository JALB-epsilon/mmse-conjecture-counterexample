import AKRecurrence

/-! # The first three coefficients depend only on the common parameter -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


namespace Table

variable {K : Type} [CommRing K]

lemma first_three (p : Triple K) :
    integrated p 0 = (D:K)^2 ∧
    integrated p 1 = -2*(D:K)^4 ∧
    integrated p 2 = 8*(D:K)^6 - 4*(D:K)^4*p.a^2 := by
  have h1 : moments p 1 = 0 := by
    rw [moments_apply p (by decide)]
    rfl
  have h2 : moments p 2 = (D:K)^2 := by
    rw [moments_apply p (by decide)]
    simp [jac,zsmul_eq_mul]
  have h3 : moments p 3 = p.a*(D:K)^2 := by
    rw [moments_apply p (by decide)]
    simp [jac,zsmul_eq_mul]
  have h00 : ratios p 0 0 = 0 := by
    rw [ratios_apply p (by decide)]
    norm_num [product,total,h1]
  have h01 : ratios p 0 1 = (D:K)^2 := by
    rw [ratios_apply p (by decide)]
    norm_num [product,total,h1,h2,h00]
  have h02 : ratios p 0 2 = p.a*(D:K)^2 := by
    rw [ratios_apply p (by decide)]
    norm_num [product,total,h1,h2,h3,h00]
  have h03 : ratios p 0 3 = moments p 4 - 3*(D:K)^4 := by
    rw [ratios_apply p (by decide)]
    norm_num [product,total,h1,h2,h3,h00,h01,zsmul_eq_mul,Nat.choose]
    ring
  have h11 : ratios p 1 1 = moments p 4 - (D:K)^4 := by
    rw [ratios_apply p (by decide)]
    norm_num [product,total,h1,h2,h3,h00,h01,zsmul_eq_mul,Nat.choose]
    ring
  norm_num [integrated,loss,product,total,h1,h2,h3,h00,h01,h02,h03,h11,zsmul_eq_mul,Nat.choose]
  constructor <;> ring

theorem early (x : Fin 5 → K) {n : ℕ} (hn : n < 3) : difference x n = 0 := by
  obtain ⟨a,b,c⟩ := first_three (left x)
  obtain ⟨d,e,f⟩ := first_three (right x)
  rw [difference]
  interval_cases n
  · rw [a,d,sub_self]
  · rw [b,e,sub_self]
  rw [c,f]
  exact sub_self _

end Table


end Three

end MMSE
