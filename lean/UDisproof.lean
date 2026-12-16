import UPUniform
import UWPrepared
import UYBatch
import UZSynthesis
import UICounterexample
import UQuadrature
import UJApprox
import UVPattern

/-! # A countably carried obstruction to MMSE identification -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

theorem unbounded_synthesis {d : ℝ} (p : Pattern 1000000 d) : Synthesis Small 1000000 d :=
  synthesis_of_complex p (p.complex_batch (by
    filter_upwards [local_approx,local_quadrature] with L ha hq
    exact ha hq) p.analytic_score p.packet_small prepared_bound p.packet_tail) p.packet_small

theorem countable_failure :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨d,⟨p⟩⟩ := exists_pattern 1000000 (by norm_num)
  exact countable_counterexample_of_synthesis (by norm_num) sector_conversion inversion (unbounded_synthesis p)

end Inverse

end MMSE
