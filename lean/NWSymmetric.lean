import NWAnalytic

/-! # Even likelihood differences and their Gaussian integrals -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace Representation

open Metric Low
variable {μ ν : Measure ℝ} {a s d C r : ℝ} {F : ℂ → ℂ → ℂ} {l : Filter ℝ}

def evenPart (R : Representation μ) (q z : ℂ) := R.Q q z + R.Q q (-z)

def contrast (R : Representation μ) (S : Representation ν) (q z : ℂ) :=
  R.evenPart q z - S.evenPart q z

lemma contrast_even (R : Representation μ) (S : Representation ν) (q z : ℂ) :
    R.contrast S q (-z) = R.contrast S q z := by
  simp [contrast,evenPart,add_comm]

lemma even_formula (R : Representation μ) (hs : 0 < s) :
    Integrable (fun t : ℝ => gauss s t * R.evenPart s t) ∧
    (∫ t : ℝ, gauss s t * R.evenPart s t) = ((2*√(2*π*s)*mmse μ s : ℝ) : ℂ) := by
  let f := fun t : ℝ => gauss s t * R.Q s t
  have he : (fun t : ℝ => gauss s t * R.evenPart s t) = fun t => f t + f (-t) := by
    ext1 t
    rw [evenPart,mul_add]
    unfold f
    rw [Truncation.weight_symm,Complex.ofReal_neg]
  have hi : Integrable f := R.integrable hs
  rw [he]
  refine ⟨hi.add hi.comp_neg,?_⟩
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self]
  unfold f
  rw [R.formula s hs]
  push_cast
  ring

lemma contrast_formula (R : Representation μ) (S : Representation ν) (hs : 0 < s) :
    Integrable (fun t : ℝ => gauss s t * R.contrast S s t) ∧
    (∫ t : ℝ, gauss s t * R.contrast S s t) =
      ((2*√(2*π*s)*(mmse μ s - mmse ν s) : ℝ) : ℂ) := by
  obtain ⟨hR,he⟩ := R.even_formula hs
  obtain ⟨hS,hf⟩ := S.even_formula hs
  simp only [contrast,mul_sub]
  exact ⟨hR.sub hS,by rw [integral_sub hR hS,he,hf,Complex.ofReal_sub]⟩


lemma even_control (R : Representation μ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ q : ℂ, ‖q‖ ≤ d → ∀ t : ℝ,
      AnalyticAt ℂ (Function.uncurry R.evenPart) (q,t) ∧
        ‖R.evenPart q t‖ ≤ C * Real.exp (C*t^2) := by
  obtain ⟨d,C,B,hd,hC,_,_,h⟩ := R.control 0 le_rfl
  simp only [Complex.ofReal_zero,sub_zero] at h
  refine ⟨d,max (2*C) B,hd,by positivity,fun q hq t => ?_⟩
  obtain ⟨hp,hp'⟩ := h q hq t
  obtain ⟨hn,hn'⟩ := h q hq (-t)
  rw [Complex.ofReal_neg] at hn
  rw [Complex.ofReal_neg,neg_sq] at hn'
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,-p.2)) (q,(t:ℂ)) :=
    analyticAt_fst.prod analyticAt_snd.neg
  refine ⟨hp.add (hn.comp' (f:=fun p : ℂ × ℂ => (p.1,-p.2)) ha),?_⟩
  refine (norm_add_le _ _).trans ((add_le_add hp' hn').trans ?_)
  rw [← two_mul,← mul_assoc]
  exact mul_le_mul (le_max_left _ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    (by positivity) (by positivity)

lemma contrast_control (R : Representation μ) (S : Representation ν) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ q : ℂ, ‖q‖ ≤ d → ∀ t : ℝ,
      AnalyticAt ℂ (Function.uncurry (R.contrast S)) (q,t) ∧
        ‖R.contrast S q t‖ ≤ C * Real.exp (C*t^2) := by
  obtain ⟨d,C,hd,hC,h⟩ := R.even_control
  obtain ⟨e,D,he,hD,g⟩ := S.even_control
  refine ⟨min d e,C+D,by positivity,by positivity,fun q hq t => ?_⟩
  obtain ⟨hp,hp'⟩ := h q (le_min_iff.mp hq).1 t
  obtain ⟨hn,hn'⟩ := g q (le_min_iff.mp hq).2 t
  refine ⟨hp.sub hn,(norm_sub_le _ _).trans ((add_le_add hp' hn').trans ?_)⟩
  rw [add_mul]
  gcongr <;> linarith

end Representation

end SamplingLaw

end MMSE
