import UHeat
import VTLower

/-! # Failure of injectivity of the Gaussian conditional mean-square error -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Inverse Heat

/-- A counterexample to the MMSE conjecture with countably carried,
centered inputs of unit variance, including the endpoint at zero. -/
theorem countable_counterexample :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ b η : ℝ, η = 1 ∨ η = -1 → ν ≠ μ.map (fun x => b+η*x)) ∧
      (∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0) ∧
      let P := μ.prod (gaussianReal 0 1)
      let Q := ν.prod (gaussianReal 0 1)
      let X := fun w : ℝ × ℝ => w.1
      let Z := fun w : ℝ × ℝ => w.2
      HasLaw X μ P ∧ HasLaw X ν Q ∧
      HasLaw Z (gaussianReal 0 1) P ∧ HasLaw Z (gaussianReal 0 1) Q ∧
      IndepFun X Z P ∧ IndepFun X Z Q ∧
      ∀ s : ℝ, 0 ≤ s →
        let Y := fun w : ℝ × ℝ => √s * X w + Z w
        let f := fun w => (X w - P[X | MeasurableSpace.comap Y inferInstance] w)^2
        let g := fun w => (X w - Q[X | MeasurableSpace.comap Y inferInstance] w)^2
        Integrable f P ∧ Integrable g Q ∧ (∫ w, f w ∂P) = (∫ w, g w ∂Q) := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',he,hn,hc⟩ := normalized_failure
  have C := canonical hi
  have D := canonical hj
  refine ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',fun b r hr h => hn ⟨b,r,hr,h⟩,
    hc,
    C.input,D.input,C.gaussian,D.gaussian,C.indep,D.indep,?_⟩
  intro s hs
  exact ⟨C.loss_int s,D.loss_int s,
    (C.formula s).2.trans ((he s hs).trans (D.formula s).2.symm)⟩

/-- Common Gaussian smoothing yields examples with bounded strictly positive
densities admitting entire extensions. The smoothing variance may be any
prescribed number strictly between zero and one. -/
theorem analytic_counterexample (t : ℝ≥0) (ht : 0 < t) (ht' : t < 1) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ b η : ℝ, η = 1 ∨ η = -1 → ν ≠ μ.map (fun x => b+η*x)) ∧
      (1/2 ≤ (t:ℝ) → ∀ ρ ∈ ({μ,ν} : Set (Measure ℝ)), ∀ A : Set ℝ, MeasurableSet A →
        |ρ.real A - (gaussianReal 0 1).real A| ≤ 1-t) ∧
      (∃ A B : Measure ℝ, IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧
        μ = A ∗ gaussianReal 0 t ∧ ν = B ∗ gaussianReal 0 t ∧
        ∃ S T : Set ℝ, S.Countable ∧ T.Countable ∧ A Sᶜ = 0 ∧ B Tᶜ = 0) ∧
      (∀ ρ ∈ ({μ,ν} : Set (Measure ℝ)), ∃ (f : ℝ → ℝ) (F : ℂ → ℂ),
        ρ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        (∀ x, 0 < f x) ∧ (∀ x, f x ≤ (√(2*π*t))⁻¹) ∧
        (∀ z, AnalyticAt ℂ F z) ∧ (∀ x : ℝ, F x = (f x : ℂ))) ∧
      let P := μ.prod (gaussianReal 0 1)
      let Q := ν.prod (gaussianReal 0 1)
      let X := fun w : ℝ × ℝ => w.1
      let Z := fun w : ℝ × ℝ => w.2
      HasLaw X μ P ∧ HasLaw X ν Q ∧
      HasLaw Z (gaussianReal 0 1) P ∧ HasLaw Z (gaussianReal 0 1) Q ∧
      IndepFun X Z P ∧ IndepFun X Z Q ∧
      ∀ s : ℝ, 0 ≤ s →
        let Y := fun w : ℝ × ℝ => √s * X w + Z w
        let f := fun w => (X w - P[X | MeasurableSpace.comap Y inferInstance] w)^2
        let g := fun w => (X w - Q[X | MeasurableSpace.comap Y inferInstance] w)^2
        Integrable f P ∧ Integrable g Q ∧ (∫ w, f w ∂P) = (∫ w, g w ∂Q) := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',he,hn,A,B,hA,hB,hu,hw,mA,mB,iA,iB,vA,vB,hS⟩ :=
    heat_failure t ht'
  have C := canonical hi
  have D := canonical hj
  refine ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',fun b r hr h => hn ⟨b,r,hr,h⟩,
    ?_,⟨A,B,hA,hB,hu,hw,hS⟩,?_,
    C.input,D.input,C.gaussian,D.gaussian,C.indep,D.indep,?_⟩
  · intro ht₂ ρ h
    rcases (show ρ = smooth A t ∨ ρ = smooth B t by simpa [hu,hw] using h) with rfl|rfl
    · exact close_to_normal iA mA vA ht₂ (by exact_mod_cast ht'.le)
    exact close_to_normal iB mB vB ht₂ (by exact_mod_cast ht'.le)
  · intro ρ h
    rcases (show ρ = smooth A t ∨ ρ = smooth B t by simpa [hu,hw] using h) with rfl|rfl
    · exact smooth_entire_density A ht
    exact smooth_entire_density B ht
  intro s hs
  exact ⟨C.loss_int s,D.loss_int s,
    (C.formula s).2.trans ((he s hs).trans (D.formula s).2.symm)⟩

/-- No total variation neighborhood of the standard Gaussian has an injective
MMSE transform, even for standardized, positive entire densities. -/
theorem local_counterexample {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ b η : ℝ, η = 1 ∨ η = -1 → ν ≠ μ.map (fun x => b+η*x)) ∧
      (∀ ρ ∈ ({μ,ν} : Set (Measure ℝ)), ∀ A : Set ℝ, MeasurableSet A →
        |ρ.real A - (gaussianReal 0 1).real A| ≤ ε/2) ∧
      (∀ ρ ∈ ({μ,ν} : Set (Measure ℝ)), ∃ (f : ℝ → ℝ) (F : ℂ → ℂ),
        ρ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        (∀ x, 0 < f x) ∧ (∀ z, AnalyticAt ℂ F z) ∧ (∀ x : ℝ, F x = (f x : ℂ))) ∧
      let P := μ.prod (gaussianReal 0 1)
      let Q := ν.prod (gaussianReal 0 1)
      let X := fun w : ℝ × ℝ => w.1
      let Z := fun w : ℝ × ℝ => w.2
      HasLaw X μ P ∧ HasLaw X ν Q ∧
      HasLaw Z (gaussianReal 0 1) P ∧ HasLaw Z (gaussianReal 0 1) Q ∧
      IndepFun X Z P ∧ IndepFun X Z Q ∧
      ∀ s : ℝ, 0 ≤ s →
        let Y := fun w : ℝ × ℝ => √s * X w + Z w
        let f := fun w => (X w - P[X | MeasurableSpace.comap Y inferInstance] w)^2
        let g := fun w => (X w - Q[X | MeasurableSpace.comap Y inferInstance] w)^2
        Integrable f P ∧ Integrable g Q ∧ (∫ w, f w ∂P) = (∫ w, g w ∂Q) := by
  let r := min ε 1
  have h : 0 < r := lt_min hε zero_lt_one
  have h' : r ≤ 1 := min_le_right _ _
  let t : ℝ≥0 := ⟨1-r/2,by linarith⟩
  have ht : (t:ℝ) = 1-r/2 := rfl
  have ht₁ : 0 < (t:ℝ) := by linarith
  have ht₂ : (t:ℝ) < 1 := by linarith
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',hn,hc,_,hd,hf⟩ :=
    analytic_counterexample t ht₁ ht₂
  refine ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',hn,?_,?_,hf⟩
  · intro ρ hρ A hA
    exact (hc (by linarith) ρ hρ A hA).trans (by linarith [show r ≤ ε from min_le_left _ _])
  intro ρ hρ
  obtain ⟨f,F,h₁,h₂,_,h₃,h₄⟩ := hd ρ hρ
  exact ⟨f,F,h₁,h₂,h₃,h₄⟩
end MMSE
