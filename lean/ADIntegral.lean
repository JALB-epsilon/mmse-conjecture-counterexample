import AThree
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Smooth parameter dependence of an integral on the unit interval -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design
open scoped ContDiff
open Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Set E}

private def partialFirst (f : E × ℝ → F) (z : E × ℝ) :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma partial_smooth (ho : IsOpen U) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (partialFirst f) (U ×ˢ univ) :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen (ho.prod isOpen_univ)).mp hf).2.clm_comp
    contDiffOn_const

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma slice_continuous {f : E × ℝ → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
    {x : E} (hx : x ∈ U) : Continuous (fun u => f (x,u)) := by
  apply continuousOn_univ.mp
  exact hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ _ => ⟨hx,mem_univ _⟩)

private lemma integral_derivative (ho : IsOpen U) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun x => ∫ u in Icc (0:ℝ) 1, f (x,u))
      (∫ u in Icc (0:ℝ) 1, partialFirst f (x,u)) x := by
  have hU := ho.mem_nhds hx
  have hg := partial_smooth ho hf
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  have hK := (isCompact_closedBall x r).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (hg.continuousOn.mono (Set.prod_mono hsub (subset_univ _)))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y u => f (y,u)) (F':=fun y u => partialFirst f (y,u))
    (bound:=fun _ => C) (closedBall_mem_nhds x hr) ?_
    (slice_continuous hf hx).continuousOn.integrableOn_Icc
    (slice_continuous hg hx).aestronglyMeasurable ?_ (integrable_const _) ?_
  · filter_upwards [hU] with y hy
    exact (slice_continuous hf hy).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu y hy
    exact hC (y,u) ⟨hy,hu⟩
  apply ae_of_all
  intro u y hy
  have hd := (hf.differentiableOn (by simp)).differentiableAt
    ((ho.prod isOpen_univ).mem_nhds (show (y,u) ∈ U ×ˢ univ from ⟨hsub hy,mem_univ _⟩))
  exact hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left _ _)

theorem smooth_integral (ho : IsOpen U) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ u in Icc (0:ℝ) 1, f (x,u)) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (integral_derivative ho hf hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun _ hx => (integral_derivative ho hf hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    exact (ih (partial_smooth ho hf)).congr fun _ hx => (integral_derivative ho hf hx).fderiv


end Design

end Three

end MMSE
