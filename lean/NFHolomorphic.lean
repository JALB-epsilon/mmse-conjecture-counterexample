import NFBound
import ZCContour
import Mathlib.Analysis.Complex.AbsMax

/-! # Holomorphy of the normalized integral through zero -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Low

namespace Truncation

open Metric Primitive
variable {l : Filter ℝ} {F : ℂ → ℂ → ℂ} {U : Set ℂ}
variable {s : ℂ} {d C R B D K x y : ℝ} {n : ℕ}
open Contour

lemma interval_diff (R : ℝ)
    (ha : ∀ᶠ q : ℂ in 𝓝 s, ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (q,t)) :
    DifferentiableAt ℂ (fun q : ℂ => ∫ t : ℝ in -R..R, F q t) s := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp ha
  have hs : closedBall s r ∈ 𝓝 s := closedBall_mem_nhds _ hr
  have hc (q : ℂ) (hq : q ∈ closedBall s r) : Continuous (fun t : ℝ => F q t) :=
    continuous_iff_continuousAt.mpr fun t =>
      (h hq t).continuousAt.comp (f:=fun u : ℝ => (q,(u:ℂ))) (by fun_prop)
  have hd : ContinuousOn (fun p : ℂ × ℝ => Contour.firstDeriv F p.1 p.2)
      (closedBall s r ×ˢ uIcc (-R) R) := by
    rintro ⟨q,t⟩ ⟨hq,_⟩
    have hj : ContinuousAt (fun p : ℂ × ℝ => (p.1,(p.2:ℂ))) (q,t) := by fun_prop
    exact (((h hq t).fderiv.continuousAt.comp (f:=fun p : ℂ × ℝ => (p.1,(p.2:ℂ))) hj).clm_apply continuousAt_const).continuousWithinAt
  have hd' : Continuous (fun t : ℝ => Contour.firstDeriv F s t) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((h (mem_closedBall_self hr.le) t).fderiv.continuousAt.comp
        (f:=fun u : ℝ => (s,(u:ℂ))) (by fun_prop)).clm_apply continuousAt_const
  obtain ⟨B,hB⟩ := ((isCompact_closedBall s r).prod
    (isCompact_uIcc (a := -R) (b := R))).exists_bound_of_continuousOn hd
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun q t => F q t) (F' := fun q t => Contour.firstDeriv F q t) (bound := fun _ => B)
    (a := -R) (b := R) (μ := volume) hs ?_
    ((hc _ (mem_closedBall_self hr.le)).intervalIntegrable _ _)
    hd'.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2.differentiableAt
  · filter_upwards [hs] with q hq
    exact (hc q hq).aestronglyMeasurable
  · exact ae_of_all _ fun t ht q hq => hB (q,t) ⟨hq,uIoc_subset_uIcc ht⟩
  · exact ae_of_all _ fun t _ q hq => hasDerivAt_firstDeriv (h hq t)


lemma normalized_diff (R : ℝ) (hs : ‖s‖ < d) (hn : s ≠ 0)
    (ha : ∀ q : ℂ, ‖q‖ ≤ d → ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (q,t)) :
    DifferentiableAt ℂ (normalized F R) s := by
  have hw : AnalyticAt ℂ (fun q => gauss q R) s :=
    (gauss_analytic (z:=(R:ℂ)) hn).comp' (f:=fun q : ℂ => (q,(R:ℂ)))
      (analyticAt_id.prod analyticAt_const)
  refine DifferentiableAt.div (c:=truncated F R) (d:=fun q => gauss q R)
    (interval_diff (F:=fun q z => gauss q z * F q z) R ?_) hw.differentiableAt (weight_ne _ _)
  filter_upwards [eventually_ne_nhds hn,continuous_norm.continuousAt.eventually
    (ge_mem_nhds hs)] with q hq hq'
  exact fun t => (gauss_analytic hq).mul (ha q hq' t)

lemma analytic_extension [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hf : Flat l F)
    (he : ∀ s z, F s (-z) = F s z) (hd : 0 < d) (hR : 0 < R)
    (ha : ∀ q : ℂ, ‖q‖ ≤ d → ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (q,t)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall 0 (d/2)) ∧
      ∀ s ≠ 0, g s = normalized F R s := by
  have hd' : DifferentiableOn ℂ (normalized F R) (closedBall 0 (d/2) \ {0}) :=
    fun s hs => (normalized_diff R (by linarith [mem_closedBall_zero_iff.mp hs.1] : ‖s‖ < d)
      hs.2 ha).differentiableWithinAt
  have hb := bounded hl hf he (ha 0 (by simpa using hd.le)) hR
  exact ⟨_,Complex.differentiableOn_update_limUnder_of_isLittleO
    (closedBall_mem_nhds _ (half_pos hd)) hd' hb.isLittleO_sub_self_inv,
    fun _ hs => Function.update_of_ne hs _ _⟩


lemma norm_inside [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hf : Flat l F)
    (he : ∀ s z, F s (-z) = F s z) (hd : 0 < d) (hR : 0 < R)
    (ha : ∀ q : ℂ, ‖q‖ ≤ d → ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (q,t))
    (hB : ∀ q : ℂ, ‖q‖ = d/2 → ‖normalized F R q‖ ≤ B)
    (hs : ‖s‖ ≤ d/2) (hn : s ≠ 0) : ‖normalized F R s‖ ≤ B := by
  obtain ⟨g,hg,heq⟩ := analytic_extension hl hf he hd hR ha
  rw [← heq s hn]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl_ball (Subset.refl _)) ?_ ?_
  · rw [frontier_ball _ (half_pos hd).ne']
    intro q hq
    rw [mem_sphere,dist_zero_right] at hq
    have hnq : q ≠ 0 := norm_pos_iff.mp (hq.symm ▸ half_pos hd)
    rw [heq q hnq]
    exact hB q hq
  · rw [closure_ball _ (half_pos hd).ne']
    exact mem_closedBall_zero_iff.mpr hs

end Truncation

end Low

end MMSE
