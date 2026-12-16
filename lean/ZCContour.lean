import ZSetup
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Holomorphic dependence of a contour integral on a parameter -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Contour

variable {F : ℂ → ℂ → ℂ} {p c : ℂ} {R : ℝ}

lemma analytic_near_circle
    (ha : ∀ z ∈ sphere c R, AnalyticAt ℂ (Function.uncurry F) (p, z)) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ sphere c R, AnalyticAt ℂ (Function.uncurry F) (q, z) := by
  have h : ({p} : Set ℂ) ×ˢ sphere c R ⊆
      {x | AnalyticAt ℂ (Function.uncurry F) x} := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    change x = p at hx
    subst x
    exact ha z hz
  obtain ⟨u, v, hu, _, hpu, hv, huv⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_sphere c R) (isOpen_analyticAt ℂ _) h
  filter_upwards [hu.mem_nhds (hpu (mem_singleton p))] with q hq
  exact fun z hz => huv (show (q, z) ∈ u ×ˢ v from ⟨hq, hv hz⟩)

def firstDeriv (F : ℂ → ℂ → ℂ) (p z : ℂ) :=
  fderiv ℂ (Function.uncurry F) (p, z) (1, 0)

lemma hasDerivAt_firstDeriv {z : ℂ}
    (ha : AnalyticAt ℂ (Function.uncurry F) (p, z)) :
    HasDerivAt (fun q => F q z) (firstDeriv F p z) p := by
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt p
    ((hasDerivAt_id' p).prodMk (hasDerivAt_const p z))

lemma hasDerivAt_circle (hR : 0 ≤ R)
    (ha : ∀ z ∈ sphere c R, AnalyticAt ℂ (Function.uncurry F) (p, z)) :
    HasDerivAt (fun q => ∮ z in C(c,R), F q z)
      (∮ z in C(c,R), firstDeriv F p z) p := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (analytic_near_circle ha)
  have hs : closedBall p r ∈ 𝓝 p := closedBall_mem_nhds _ hr
  have hd : ContinuousOn (Function.uncurry (firstDeriv F))
      (closedBall p r ×ˢ sphere c R) := by
    rintro ⟨q, z⟩ ⟨hq, hz⟩
    exact ((h hq z hz).fderiv.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨B, hB⟩ := ((isCompact_closedBall p r).prod
    (isCompact_sphere c R)).exists_bound_of_continuousOn hd
  let J (G : ℂ → ℂ → ℂ) (q : ℂ) (θ : ℝ) :=
    deriv (circleMap c R) θ * G q (circleMap c R θ)
  have dc : Continuous (deriv (circleMap c R)) := by
    simp only [funext (deriv_circleMap c R)]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hc (q : ℂ) (hq : q ∈ closedBall p r) : Continuous (J F q) := by
    refine dc.mul ?_
    exact ContinuousOn.comp_continuous
      (g := Function.uncurry F) (s := closedBall p r ×ˢ sphere c R)
      (fun x hx => (h hx.1 x.2 hx.2).continuousAt.continuousWithinAt)
      (continuous_const.prodMk (continuous_circleMap c R))
      (fun θ => ⟨hq, circleMap_mem_sphere c hR θ⟩)
  have hdc : Continuous (J (firstDeriv F) p) :=
    dc.mul (hd.comp_continuous (continuous_const.prodMk (continuous_circleMap c R))
      (fun θ => ⟨mem_closedBall_self hr.le, circleMap_mem_sphere c hR θ⟩))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := J F) (F' := J (firstDeriv F)) (bound := fun _ => R * B)
    (a := 0) (b := 2 * π) (μ := volume) hs ?_
    ((hc p (mem_closedBall_self hr.le)).intervalIntegrable _ _)
    hdc.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with q hq
    exact (hc q hq).aestronglyMeasurable
  · filter_upwards with θ _ q hq
    simp [J, abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left
      (hB (q, circleMap c R θ) ⟨hq, circleMap_mem_sphere c hR θ⟩) hR
  · filter_upwards with θ _ q hq
    exact (hasDerivAt_firstDeriv (h hq _ (circleMap_mem_sphere c hR θ))).const_mul _

lemma analyticAt_circle (hR : 0 ≤ R)
    (ha : ∀ z ∈ sphere c R, AnalyticAt ℂ (Function.uncurry F) (p, z)) :
    AnalyticAt ℂ (fun q => ∮ z in C(c,R), F q z) p := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [analytic_near_circle ha] with q hq
  exact (hasDerivAt_circle hR hq).differentiableAt

lemma hasDerivAt_circle_of_deriv {G : ℂ → ℂ} (hR : 0 ≤ R)
    (ha : ∀ z ∈ sphere c R, AnalyticAt ℂ (Function.uncurry F) (p, z))
    (hg : ∀ z ∈ sphere c R, HasDerivAt (fun q => F q z) (G z) p) :
    HasDerivAt (fun q => ∮ z in C(c,R), F q z) (∮ z in C(c,R), G z) p := by
  have e : (∮ z in C(c,R), firstDeriv F p z) = ∮ z in C(c,R), G z :=
    circleIntegral.integral_congr hR
      (fun z hz => (hasDerivAt_firstDeriv (ha z hz)).unique (hg z hz))
  rw [← e]
  exact hasDerivAt_circle hR ha

lemma gauss_analytic {z : ℂ} (hp : p ≠ 0) :
    AnalyticAt ℂ (Function.uncurry gauss) (p, z) := by
  have h : AnalyticAt ℂ (fun x : ℂ × ℂ => 2 * x.1) (p,z) :=
    analyticAt_const.mul analyticAt_fst
  exact ((analyticAt_snd.pow 2).neg.div h (mul_ne_zero two_ne_zero hp)).cexp

set_option backward.isDefEq.respectTransparency false in
lemma vanish_propagates (hR : 0 ≤ R)
    (ha : ∀ t : ℝ, 0 < t → ∀ z ∈ sphere c R,
      AnalyticAt ℂ (Function.uncurry F) (-(t : ℂ), z))
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, Vanish F (-(t : ℂ)) c R) :
    ∀ t : ℝ, 0 < t → Vanish F (-(t : ℂ)) c R := by
  let G (s z : ℂ) := gauss s z * F s z
  let J (t : ℝ) := ∮ z in C(c,R), G (-(t : ℂ)) z
  have hJ : AnalyticOnNhd ℝ J (Ioi 0) := by
    intro t ht
    have hG : ∀ z ∈ sphere c R, AnalyticAt ℂ (Function.uncurry G) (-(t : ℂ), z) :=
      fun z hz => (gauss_analytic (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
        (ne_of_gt ht)))).mul (ha t ht z hz)
    exact (analyticAt_circle hR hG).restrictScalars.comp (f := fun s : ℝ => -(s : ℂ)) (x := t)
      (Complex.ofRealCLM.analyticAt t).neg
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  obtain ⟨t, h₀, ht⟩ := exists_between (show 0 < r from hr)
  have hzero : J =ᶠ[𝓝 t] 0 := by
    filter_upwards [Ioo_mem_nhds h₀ ht] with s hs
    exact hr' hs
  have he := hJ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioi (show t ∈ Ioi 0 from h₀) hzero
  exact fun _ ht => he ht

end Contour

end Low

end MMSE
