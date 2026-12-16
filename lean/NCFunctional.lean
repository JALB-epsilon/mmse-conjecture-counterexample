import NBase
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.ContinuousMap.Compact

/-! # Entire tilted moments for compactly supported laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def tilt (s z : ℂ) (x : ℝ) := Complex.exp ((x:ℂ)*z - s*(x:ℂ)^2/2)

def moment (μ : Measure ℝ) (k : ℕ) (s z : ℂ) :=
  ∫ x : ℝ, tilt s z x * (x:ℂ)^k ∂μ

def Q (μ : Measure ℝ) (s z : ℂ) :=
  moment μ 2 s z - (moment μ 1 s z)^2 / moment μ 0 s z

omit [IsProbabilityMeasure μ] in
lemma radius (hμ : IsCompact μ.support) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᵐ x : ℝ ∂μ, |x| ≤ R := by
  obtain ⟨r,hr⟩ := hμ.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max 1 r, le_max_left _ _, ?_⟩
  filter_upwards [Measure.support_mem_ae (μ:=μ)] with x hx
  exact le_trans (by simpa using hr x hx : |x| ≤ r) (le_max_right _ _)

lemma compact_int (hμ : IsCompact μ.support) {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨r,hr⟩ := hμ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const r).mono' hf.aestronglyMeasurable
    ((show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono hr)

section Functional

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]

/-- Integration after a continuous change of variables on the compact range. -/
private def functional (hμ : IsCompact μ.support) {p : ℝ → T} (hp : Continuous p) :
    C(T,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ∫ x, f (p x) ∂μ
       map_add' := fun f g => integral_add
         (compact_int hμ (f.continuous.comp hp)) (compact_int hμ (g.continuous.comp hp))
       map_smul' := fun c f => integral_const_mul c (fun x => f (p x)) } : C(T,ℂ) →ₗ[ℂ] ℂ)
    1 (by
      intro f
      change ‖∫ x, f (p x) ∂μ‖ ≤ 1 * ‖f‖
      simpa using norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x => f (p x))
        (Eventually.of_forall fun x => f.norm_coe_le_norm (p x)))

private lemma exp_apply (f : C(T,ℂ)) (t : T) :
    (NormedSpace.exp f) t = Complex.exp (f t) := by
  rw [Complex.exp_eq_exp_ℂ]
  have hc : Continuous (fun f : C(T,ℂ) => f t) := continuous_eval_const t
  exact @NormedSpace.map_exp C(T,ℂ) ℂ _ _ (inferInstanceAs (CompleteSpace C(T,ℂ)))
    _ _ _ _ _ (ContinuousMap.evalAlgHom ℂ ℂ t) hc f

end Functional

/-- Joint analyticity follows by exponentiating in the Banach algebra of
continuous functions on a compact interval and applying the integration map. -/
lemma analytic_moment (hμ : IsCompact μ.support) (k : ℕ) (u : ℂ × ℂ) :
    AnalyticAt ℂ (Function.uncurry (moment μ k)) u := by
  obtain ⟨R,hR,hx⟩ := radius hμ
  have h : -R ≤ R := by linarith
  let T := ↥(Icc (-R) R)
  let p : ℝ → T := projIcc (-R) R h
  let X : C(↥(Icc (-R) R),ℂ) := ⟨fun x => ((x:ℝ):ℂ), by fun_prop⟩
  let I : C(T,ℂ) →L[ℂ] ℂ := functional hμ (p:=p) continuous_projIcc
  let g : ℂ × ℂ → C(T,ℂ) := fun v => v.2 • X - (v.1/2) • (X^2)
  have hg : AnalyticAt ℂ g u :=
    (analyticAt_snd.smul analyticAt_const).sub
      (analyticAt_fst.div_const.smul analyticAt_const)
  have hex : AnalyticAt ℂ (fun v => NormedSpace.exp (g v)) u :=
    (@NormedSpace.exp_analytic ℂ C(T,ℂ) _ _ _ _ _
      (inferInstanceAs (CompleteSpace C(T,ℂ))) _).comp' hg
  have he : Function.uncurry (moment μ k) =
      fun v => I (NormedSpace.exp (g v) * X^k) := by
    funext v
    refine integral_congr_ae ?_
    filter_upwards [hx] with x hx
    have hX : X (p x) = (x:ℂ) := by
      dsimp only [p]
      rw [projIcc_of_mem h (abs_le.mp hx)]
      rfl
    simp only [g, ContinuousMap.mul_apply, exp_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.pow_apply, hX, smul_eq_mul, tilt]
    ring_nf
  rw [he]
  exact (I.analyticAt _).comp' (hex.mul analyticAt_const)

end CompactLaw

end SamplingLaw

end MMSE
