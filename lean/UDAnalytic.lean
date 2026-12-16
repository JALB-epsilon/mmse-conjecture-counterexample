import UDRisk
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Holomorphic dependence of the physical Gaussian profile -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

open Metric

/-- Integrable domination gives a holomorphic parameter integral. Only the
parameter slices need to be differentiable. The derivative is measurable
as the limit of the difference quotients. -/
theorem holomorphic_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {s : ℂ} {M : α → ℝ} (hM : Integrable M μ)
    (hmeas : ∀ z, AEStronglyMeasurable (F z) μ)
    (h : ∀ᶠ z in 𝓝 s, ∀ y, DifferentiableAt ℂ (fun u => F u y) z ∧ ‖F z y‖ ≤ M y) :
    AnalyticAt ℂ (fun z => ∫ y, F z y ∂μ) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_nhds] with v hv
  obtain ⟨r, hr, hh⟩ := nhds_basis_closedBall.mem_iff.mp hv
  have hall : ∀ z ∈ closedBall v r, ∀ y,
      DifferentiableAt ℂ (fun u => F u y) z ∧ ‖F z y‖ ≤ M y := fun _ hz => hh hz
  have hmid := mem_closedBall_self (x := v) hr.le
  let D := fun z y => deriv (fun u => F u y) z
  have hdm : AEStronglyMeasurable (D v) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] v)
      (f := fun z y => slope (fun u => F u y) v z) ?_ ?_
    · intro z
      simp only [slope_def_field, div_eq_mul_inv]
      exact ((hmeas z).sub (hmeas v)).mul aestronglyMeasurable_const
    · exact ae_of_all _ fun y => hasDerivAt_iff_tendsto_slope.mp (hall v hmid y).1.hasDerivAt
  have hbound : ∀ y, ∀ z ∈ closedBall v (r/2), ‖D z y‖ ≤ M y / (r/2) := by
    intro y z hz
    have hsub : closedBall z (r/2) ⊆ closedBall v r := by
      apply closedBall_subset_closedBall'
      rw [mem_closedBall] at hz
      linarith
    have hd : DifferentiableOn ℂ (fun u => F u y) (closedBall v r) :=
      fun u hu => (hall u hu y).1.differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (hd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
      (fun u hu => (hall u (hsub (sphere_subset_closedBall hu)) y).2)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (closedBall_mem_nhds v (half_pos hr)) (Eventually.of_forall hmeas)
    (hM.mono' (hmeas v) (ae_of_all _ fun y => (hall v hmid y).2))
    hdm (ae_of_all _ hbound) (hM.div_const (r/2))
    (ae_of_all _ fun y u hu =>
      (hall u (closedBall_subset_closedBall (half_le_self hr.le) hu) y).1.hasDerivAt)).2.differentiableAt


variable {P Q : Cloud} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → Cloud}

lemma cpow_analytic (hs : 0 < s.re) (c : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => z ^ c) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
  exact differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hz))

lemma prefactor_analytic (hs : 0 < s.re) : AnalyticAt ℂ prefactor s :=
  (analyticAt_id.mul (cpow_analytic hs (1/2))).div_const

namespace Cloud

lemma R_differentiable (hd : P.D s y ≠ 0) :
    DifferentiableAt ℂ (fun z => P.R z y) s := by
  have hm : DifferentiableAt ℂ (fun z => P.m z y) s :=
    DifferentiableAt.div (c := fun z => P.N z y) (d := fun z => P.D z y)
      (by unfold N ek; fun_prop) (by unfold D ek; fun_prop) hd
  unfold R ek
  fun_prop

lemma R_measurable (P : Cloud) (s : ℂ) : Measurable (P.R s) := by
  unfold R m D N ek
  fun_prop

/-- Local denominator control suffices for analytic continuation, including
the case of a truncated angular region. -/
theorem B_analytic_of_guarded {L : ℝ} (hp : 0 < s.re)
    (hg : ∀ᶠ z in 𝓝 s, P.Guarded L z) : AnalyticAt ℂ P.B s := by
  obtain ⟨u, _, hu⟩ := P.S.exists_max_image (fun u => |u|) P.nonempty
  refine (prefactor_analytic hp).mul (holomorphic_integral (F := P.R)
    ((P.Dpos_integrable (half_pos hp)).mul_const ((|u| + L*|u|)^2))
    (fun z => (P.R_measurable z).aestronglyMeasurable) ?_)
  filter_upwards [hg, Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hp))] with z hz hz'
  intro y
  refine ⟨R_differentiable (hz.D_ne y), (hz.R_support (abs_nonneg u) hu y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (P.Dpos_anti hz'.le y) (sq_nonneg _)

theorem Controlled.B_analytic (hP : P.Controlled A) (hs : Sector A s) :
    AnalyticAt ℂ P.B s := B_analytic_of_guarded hs.pos (hP.guarded_eventually hs)

end Cloud
end Inverse

end MMSE
