import AKWitness

/-! # Checked integer inequalities for all five residuals -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


namespace Witness

lemma scale_eq : ∀ i : Fin 5, multiplier i * weight (i.val+3) = weight 7 := by
  decide +kernel

lemma point_bound : ∀ i : Fin 5, (V i).natAbs ≤ 3*D := by
  decide +kernel

lemma point_positive : D ≤ V 1 ∧ D ≤ V 3 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
theorem checked :
    ∀ i : Fin 5,
      4 * (correction coord i).center.natAbs * R ≤ Λ ∧
      4 * rowSize i (correction coord i) ≤ Λ ∧
      4 * (correction coord i).mag ≤ Λ * R := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem eighth :
    -13899 * (weight 8 : ℤ) < 100 * (Table.difference coord 8).center ∧
    100 * (Table.difference coord 8).center < -13801 * (weight 8 : ℤ) ∧
    200 * (Table.difference coord 8).mag ≤ weight 8 * R := by
  decide +kernel

end Witness


end Three

end MMSE
