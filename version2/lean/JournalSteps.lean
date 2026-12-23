import UDisproof
import UJRay
import UMFrame
import NCFormula
import NBase

/-! # Proposition 3.2, Lemma 5.2 and the hypothesis of Remark 10.2 without auxiliary assumptions -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Journal
open Complex (I)

/-- Proposition 3.2, with the existence of the radius `d`. -/
theorem approximation : ∃ d ≥ (1:ℝ), Inverse.Synthesis Inverse.Small 1000000 d := by
  obtain ⟨d, ⟨p⟩⟩ := Inverse.exists_pattern 1000000 (by norm_num)
  exact ⟨d, p.radius, Inverse.unbounded_synthesis p⟩

/-- Lemma 5.2, uniformly on the frequency rectangle. -/
theorem first_pole (K : ℝ) : ∃ C : ℝ, ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ,
    |ζ.re - N^2/π| ≤ K → |ζ.im| ≤ K →
    Integrable (Inverse.Mellin.rawRes N ζ) ∧
    ‖Inverse.Mellin.tail N ζ (Inverse.Mellin.logistic N) -
      4 * π * I * ∫ z, Inverse.Mellin.rawRes N ζ z‖ ≤ C * Real.exp (-(106/100)*N) := by
  refine ⟨Inverse.Mellin.shiftCost K, ?_⟩
  exact (Inverse.Mellin.frame_out (B := K) (T := K) Inverse.Mellin.frame_window).mono
    fun N h ζ hr hi => ⟨(h ζ hr hi).rawRes_int, (h ζ hr hi).tail_error (h ζ hr hi).rawRes_int⟩

/-- A law with finite second moment that satisfies the conclusion of Lemma 10.1 has a
`Representation`. The integral formula for the MMSE is not an additional assumption. -/
def representation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ => x^2) μ)
    (h : ∀ a : ℝ, 0 ≤ a → ∃ d C B : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ B ∧ 2*a*B < 1 ∧
      ∀ s : ℂ, ‖s-a‖ ≤ d → ∀ z : ℝ,
        AnalyticAt ℂ (Function.uncurry (SamplingLaw.CompactLaw.Q μ)) (s,z) ∧
        ‖SamplingLaw.CompactLaw.Q μ s z‖ ≤ C * Real.exp (B*z^2)) :
    SamplingLaw.Representation μ :=
  ⟨SamplingLaw.CompactLaw.Q μ, SamplingLaw.CompactLaw.formula hi, h⟩

#print axioms approximation
#print axioms first_pole
#print axioms representation
end MMSE.Journal
