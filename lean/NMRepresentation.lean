import NMFormula
import NMBounds

/-! # Gaussian mixture likelihood representations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Mix

variable {n : ℕ} (A : Mix n)

theorem control (a : ℝ) (ha : 0 ≤ a) :
    ∃ d C B : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ B ∧ 2*a*B < 1 ∧
      ∀ s : ℂ, ‖s-a‖ ≤ d → ∀ z : ℝ, AnalyticAt ℂ (Function.uncurry A.Q) (s,z) ∧
        ‖A.Q s z‖ ≤ C * Real.exp (B*z^2) := by
  obtain ⟨B,C,δ,hB,hC,hδ,hgap,hcoef⟩ := A.bounds_eventually ha
  obtain ⟨d,hd,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hcoef.and (A.lower_all ha))
  refine ⟨d,Real.exp (C+C^2/(4*δ))*(C+6*C^2+6*C^2/δ),B+2*δ,hd,by positivity,
    by positivity,hgap,?_⟩
  intro s hs z
  have hh : s ∈ Metric.closedBall (a:ℂ) d := by rw [Metric.mem_closedBall,dist_eq_norm_sub]; exact hs
  obtain ⟨hb,hg⟩ := h hh
  exact ⟨A.Q_analytic hb.pos (A.likelihood_ne (hg z)),hb.bound hδ hC z (hg z)⟩

/-- Gaussian mixtures admit the representation also with coincident components
and zero variances. -/
def representation : Representation A.law where
  Q := A.Q
  formula := A.formula
  control := A.control

end MMSE.SamplingLaw.Mix
