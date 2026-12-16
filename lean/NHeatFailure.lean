import NNegation

/-! # Simultaneous equality of Gaussian risks and entropies at all heat times -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Heat

theorem countable_counterexample_entropy :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ b η : ℝ, η = 1 ∨ η = -1 → ν ≠ μ.map (fun x => b+η*x)) ∧
      (∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0) ∧
      let D := fun (ρ : Measure ℝ) (u y : ℝ) =>
        ∫ x, gaussianPDFReal x u.toNNReal y ∂ρ
      let H := fun (ρ : Measure ℝ) (u : ℝ) =>
        -∫ y, D ρ u y * Real.log (D ρ u y)
      (∀ u > 0, Integrable (fun y => D μ u y * Real.log (D μ u y)) ∧
        Integrable (fun y => D ν u y * Real.log (D ν u y)) ∧ H μ u = H ν u) ∧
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
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',hn,hsupp,h⟩ :=
    countable_counterexample
  have he : ∀ s : ℝ, 0 < s → mmse μ s = mmse ν s := by
    intro s hp
    have hx := (h.2.2.2.2.2.2 s hp.le).2.2
    exact ((canonical hi).formula s).2.symm.trans (hx.trans ((canonical hj).formula s).2)
  exact ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',hn,hsupp,
    fun u hu => ⟨entropy_integrable hi hu,entropy_integrable hj hu,
      (mmse_iff_entropy hi hj).mp he u hu⟩,h⟩

theorem analytic_counterexample_entropy (t : ℝ≥0) (ht : 0 < t) (ht' : t < 1) :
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
      let D := fun (ρ : Measure ℝ) (u y : ℝ) =>
        ∫ x, gaussianPDFReal x u.toNNReal y ∂ρ
      let H := fun (ρ : Measure ℝ) (u : ℝ) =>
        -∫ y, D ρ u y * Real.log (D ρ u y)
      (∀ u > 0, Integrable (fun y => D μ u y * Real.log (D μ u y)) ∧
        Integrable (fun y => D ν u y * Real.log (D ν u y)) ∧ H μ u = H ν u) ∧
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
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',hn,htv,hconv,hden,h⟩ :=
    analytic_counterexample t ht ht'
  have he : ∀ s : ℝ, 0 < s → mmse μ s = mmse ν s := by
    intro s hp
    have hx := (h.2.2.2.2.2.2 s hp.le).2.2
    exact ((canonical hi).formula s).2.symm.trans (hx.trans ((canonical hj).formula s).2)
  exact ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',hn,htv,hconv,hden,
    fun u hu => ⟨entropy_integrable hi hu,entropy_integrable hj hu,
      (mmse_iff_entropy hi hj).mp he u hu⟩,h⟩

end MMSE
