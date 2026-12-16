import ZRigidity
import Mathlib.Analysis.Complex.Liouville

/-! # Holomorphic Gaussian integrals at positive signal strength -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric Low

namespace Positive

open Low.Contour

variable {F : ℂ → ℂ → ℂ} {s : ℂ} {B : ℝ → ℝ}

/-- Cauchy's estimate bounds the parameter derivative on the inner disk. -/
private lemma derivative_bound {r : ℝ} (hr : 0 < r)
    (h : ∀ u ∈ closedBall s r, ∀ x : ℝ,
      AnalyticAt ℂ (Function.uncurry F) (u, x) ∧ ‖F u x‖ ≤ B x)
    {u : ℂ} (hu : u ∈ closedBall s (r / 2)) (x : ℝ) :
    ‖Contour.firstDeriv F u x‖ ≤ B x / (r / 2) := by
  have hsub : closedBall u (r / 2) ⊆ closedBall s r := by
    apply closedBall_subset_closedBall'
    rw [mem_closedBall] at hu
    linarith
  have hd : DifferentiableOn ℂ (fun v => F v x) (closedBall s r) := by
    intro v hv
    exact (hasDerivAt_firstDeriv (h v hv x).1).differentiableAt.differentiableWithinAt
  have hin : u ∈ closedBall s r := hsub (mem_closedBall_self (half_pos hr).le)
  rw [← (hasDerivAt_firstDeriv (h u hin x).1).deriv]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    (hd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    (fun v hv => (h v (hsub (sphere_subset_closedBall hv)) x).2)

/-- A common integrable majorant gives a holomorphic integral in the parameter. -/
lemma analytic_integral (hB : Integrable B)
    (h : ∀ᶠ u in 𝓝 s, ∀ x : ℝ,
      AnalyticAt ℂ (Function.uncurry F) (u, x) ∧ ‖F u x‖ ≤ B x) :
    AnalyticAt ℂ (fun u => ∫ x : ℝ, F u x) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_nhds] with v hv
  obtain ⟨r, hr, hh⟩ := nhds_basis_closedBall.mem_iff.mp hv
  have hall : ∀ u ∈ closedBall v r, ∀ x : ℝ,
      AnalyticAt ℂ (Function.uncurry F) (u, x) ∧ ‖F u x‖ ≤ B x := fun _ hu => hh hu
  have hmid := mem_closedBall_self (x := v) hr.le
  have hc (u : ℂ) (hu : u ∈ closedBall v r) : Continuous (fun x : ℝ => F u x) := by
    rw [continuous_iff_continuousAt]
    exact fun x => (hall u hu x).1.continuousAt.comp (f := fun y : ℝ => (u, (y : ℂ)))
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
  have hd : Continuous (fun x : ℝ => Contour.firstDeriv F v x) := by
    rw [continuous_iff_continuousAt]
    intro x
    have da := (hall v hmid x).1.fderiv.continuousAt
    exact (da.comp (f := fun y : ℝ => (v, (y : ℂ)))
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt).clm_apply continuousAt_const
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u (x : ℝ) => F u x) (F' := fun u (x : ℝ) => Contour.firstDeriv F u x)
    (closedBall_mem_nhds v (half_pos hr)) ?_
    (hB.mono' (hc v hmid).aestronglyMeasurable (ae_of_all _ fun x => (hall v hmid x).2))
    hd.aestronglyMeasurable ?_ (hB.div_const (r / 2)) ?_).2.differentiableAt
  · filter_upwards [closedBall_mem_nhds v hr] with u hu
    exact (hc u hu).aestronglyMeasurable
  · exact ae_of_all _ fun x _ hu => derivative_bound hr hall hu x
  · exact ae_of_all _ fun x u hu => hasDerivAt_firstDeriv
      (hall u (closedBall_subset_closedBall (half_le_self hr.le) hu) x).1

end Positive

end MMSE
