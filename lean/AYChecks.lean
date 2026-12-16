import AYWitness

/-! # Kernel-checked bounds on the nine equations and two strict inequalities -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

namespace Certificate

lemma scale_eq : ∀ i : Fin 9, factor i * units i = weight 6 := by decide +kernel

lemma point_bound : ∀ i : Fin 9, (V i).natAbs ≤ 3*D := by decide +kernel

lemma point_estimate : ∀ i : Fin 9, (approx i - 1) * (D:ℤ) ≤ 1000 * V i ∧
    1000 * V i ≤ (approx i + 1) * D := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem checked :
    ∀ i : Fin 9,
      4 * (correction coord i).center.natAbs * R ≤ Λ ∧
      4 * rowSize i (correction coord i) ≤ Λ ∧
      4 * (correction coord i).mag ≤ Λ * R := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem seventh :
    2*((Table.difference (trunk coord) 7).mag:ℤ) <
      -(Table.difference (trunk coord) 7).center * R := by
  decide +kernel

theorem weighted :
    2*((heavier coord).mag:ℤ) < (heavier coord).center * R := by
  decide +kernel

end Certificate

end Sharp

end Three

end MMSE
