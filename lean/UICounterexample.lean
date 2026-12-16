import UIInteraction
import UGIteration

/-! # Passage from finite synthesis to countably carried laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse


open Placement

/-- The inverse synthesis and sector estimates imply the existence of two
countably carried inputs of finite second moment with identical MMSE curves. -/
theorem countable_counterexample_of_synthesis {m : ℕ} {d : ℝ} (hm : 1000000 ≤ m)
    (conv : SectorConversion Small) (inv : Inversion Small) (syn : Synthesis Small m d) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 :=
  countable_of_iteration (seed_initial (by omega) (seed_estimate m conv))
    (step_of_synthesis syn (interaction_estimate hm conv)) inv

theorem counterexample_of_synthesis {m : ℕ} {d : ℝ} (hm : 1000000 ≤ m)
    (conv : SectorConversion Small) (inv : Inversion Small) (syn : Synthesis Small m d) :
    Counterexample := by
  obtain ⟨μ,ν,hμ,hν,hμ₂,hν₂,hv,hg,_⟩ := countable_counterexample_of_synthesis hm conv inv syn
  exact ⟨μ,ν,hμ,hν,hμ₂,hν₂,hv,hg⟩


end Inverse

end MMSE
