import AThree
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # An analytic branch of a simple real root -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma line_deriv (x v : E) : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

lemma proj_first {f : ℝ → E × F} {w : E × F} (h : HasDerivAt f w 0) :
    HasDerivAt (fun t => (f t).1) w.1 0 :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

lemma proj_second {f : ℝ → E × F} {w : E × F} (h : HasDerivAt f w 0) :
    HasDerivAt (fun t => (f t).2) w.2 0 :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

lemma injective_test {x : E} {f : E → F} (hd : DifferentiableAt ℝ f x)
    (h : ∀ v : E, HasDerivAt (fun t : ℝ => f (x+t • v)) 0 0 → v = 0) :
    Function.Injective (fderiv ℝ f x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply h
  have hg := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv x v) (by simp)
  rwa [hv] at hg

variable [FiniteDimensional ℝ E]

lemma local_branch {x : E} {a b : ℝ} {g : E × ℝ → ℝ}
    (hg : ContDiffAt ℝ ω g (x,a)) (h : HasDerivAt (fun y => g (x,y)) b a)
    (hb : b ≠ 0) (hz : g (x,a) = 0) :
    ∃ q : E → ℝ, ContDiffAt ℝ ω q x ∧ q x = a ∧ ∀ᶠ z in 𝓝 x, g (z,q z) = 0 := by
  letI := FiniteDimensional.complete ℝ E
  let G : E × ℝ → E × ℝ := fun p => (p.1,g p)
  have hG : ContDiffAt ℝ ω G (x,a) := contDiffAt_fst.prodMk hg
  have hd := hG.differentiableAt (by simp)
  have hi : Function.Injective (fderiv ℝ G (x,a)) := by
    apply injective_test hd
    rintro ⟨u,v⟩ hv
    have hu : u = 0 := (line_deriv x u).unique (proj_first hv)
    subst u
    have h0 : HasDerivAt (fun t : ℝ => g (x,a+t*v)) 0 0 := by
      simpa [G] using proj_second hv
    have ht : HasDerivAt (fun t : ℝ => a+t*v) v 0 := line_deriv a v
    have he := (h.comp_of_eq 0 ht (by simp)).unique h0
    rw [(mul_eq_zero.mp he).resolve_left hb]
    rfl
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ G (x,a)).toLinearMap hi).toContinuousLinearEquiv
  have he : HasFDerivAt G (e : (E × ℝ) →L[ℝ] (E × ℝ)) (x,a) := hd.hasFDerivAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let q := hG.localInverse he hn
  have hval : G (x,a) = (x,0) := Prod.ext rfl hz
  have hp : ContDiffAt ℝ ω q (x,0) := hval ▸ hG.to_localInverse he hn
  have hq : q (x,0) = (x,a) := hval ▸ hG.localInverse_apply_image he hn
  have hs : ∀ᶠ v in 𝓝 (x,(0:ℝ)), G (q v) = v := by
    rw [← hval]
    exact (hG.hasStrictFDerivAt' he hn).eventually_right_inverse
  refine ⟨fun z => (q (z,0)).2,
    (hp.comp x (contDiffAt_id.prodMk contDiffAt_const)).snd,congrArg Prod.snd hq,?_⟩
  have ht : Tendsto (fun z : E => (z,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hs] with z h'
  have h₁ : (q (z,0)).1 = z := congrArg Prod.fst h'
  have h₂ : g (q (z,0)) = 0 := congrArg Prod.snd h'
  exact (congrArg g (show (z,(q (z,0)).2) = q (z,0) from Prod.ext h₁.symm rfl)).trans h₂


end Design

end Three

end MMSE
