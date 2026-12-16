import NCFormula
import NCControl

/-! # Representation of a compactly supported probability law -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

/-- Every compactly supported probability law admits a Gaussian integral
representation with joint complex analyticity and locally uniform growth. -/
theorem compact_representation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) : Nonempty (Representation μ) :=
  ⟨⟨CompactLaw.Q μ, CompactLaw.formula (CompactLaw.compact_int hμ (by fun_prop)),
    CompactLaw.control hμ⟩⟩

end SamplingLaw

end MMSE
