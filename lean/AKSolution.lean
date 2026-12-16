import AKRoot
import AKFirst

/-! # A pair of real Jacobi parameters with exact coefficient contact -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


def Triple.scaled (p : Triple ℝ) : Triple ℂ :=
  ⟨(D:ℂ)*p.a,(D:ℂ)^2*p.b,(D:ℂ)*p.c⟩

namespace Witness

lemma evaluate (x : Point) :
    Table.Compatible (fun (f : Point → ℝ) (z : ℂ) => (f x:ℂ) = z) := by
  constructor
  · simp
  · simp
  · intro _ _ _ _ h k
    simp [h,k]
  · intro _ _ _ _ h k
    simp [h,k]
  · intro _ _ _ _ h k
    simp [h,k]
  intro a f z h
  simp [Pi.smul_apply,zsmul_eq_mul,h]

lemma evaluate_difference (x : Point) (n : ℕ) :
    (Table.difference vars n x:ℂ) =
      Table.integrated (left x).scaled n - Table.integrated (right x).scaled n := by
  let z : Fin 5 → ℂ := fun i => vars i x
  have h := (evaluate x).map_difference (x:=vars) (y:=z) (fun _ => rfl) n
  have hl : left z = (left x).scaled := by
    simp [z,vars,scale,scaleAt,Triple.scaled,left]
  have hr : right z = (right x).scaled := by
    simp [z,vars,scale,scaleAt,Triple.scaled,right]
  rw [h,Table.difference,hl,hr]

end Witness

theorem arithmetic :
    ∃ (p q : Triple ℝ) (c : ℝ), 0 < p.b ∧ 0 < q.b ∧ -139 < c ∧ c < -138 ∧
      (∀ i < 8, Table.integrated p.scaled i = Table.integrated q.scaled i) ∧
      Table.integrated p.scaled 8 - Table.integrated q.scaled 8 = (weight 8:ℂ)*c := by
  obtain ⟨x,h₁,h₃,h,hl,hu⟩ := Witness.root
  refine ⟨left x,right x,_,h₁,h₃,hl,hu,?_,?_⟩
  · intro i hi
    have hv : Table.difference Witness.vars i x = 0 := by
      rcases lt_or_ge i 3 with hk|hk
      · exact congrFun (Table.early Witness.vars hk) x
      exact h i hk hi
    rw [← sub_eq_zero,← Witness.evaluate_difference,hv,Complex.ofReal_zero]
  have hn : (weight 8:ℂ) ≠ 0 := by exact_mod_cast (weight_pos 8).ne'
  rw [← Witness.evaluate_difference,Complex.ofReal_div,Complex.ofReal_natCast,
    mul_div_cancel₀ _ hn]


end Three

end MMSE
