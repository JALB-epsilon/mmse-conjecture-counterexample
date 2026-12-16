import NClass
import NHeatPublic

/-! # Identification and heat sampling of finite Gaussian mixtures -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Heat SamplingLaw

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {m n : ℕ} {p x : Fin m → ℝ} {q y : Fin n → ℝ}
  {b : Fin m → ℝ≥0} {c : Fin n → ℝ≥0}
  (hp : ∀ i, 0 < p i) (hp' : ∑ i, p i = 1)
  (hq : ∀ j, 0 < q j) (hq' : ∑ j, q j = 1)
  (hm : μ = ∑ i, ENNReal.ofReal (p i) • gaussianReal (x i) (b i))
  (hn : ν = ∑ j, ENNReal.ofReal (q j) • gaussianReal (y j) (c j))
include hp hp' hq hq' hm hn

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

variable (hX : Measurable X) (hZ : Measurable Z)
    (hx : HasLaw X μ P) (hz : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X Z P)
include hX hZ hx hz hind

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {Y W : Ξ → ℝ}
    (hY : Measurable Y) (hW : Measurable W)
    (hy : HasLaw Y ν Q) (hw : HasLaw W (gaussianReal 0 1) Q) (hind' : IndepFun Y W Q)
include hY hW hy hw hind'

/-- Minimum variance, total weight at the minimum, and identification of
the discrete mixing law when the reference variance is common. -/
theorem gaussian_mixture_recovery :
    let D := fun (ρ : Measure ℝ) (u y : ℝ) =>
      ∫ x, gaussianPDFReal x u.toNNReal y ∂ρ
    let H := fun (ρ : Measure ℝ) (u : ℝ) =>
      -∫ y, D ρ u y * Real.log (D ρ u y)
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    ({s : ℝ | 0 < s ∧ f s = g s}.Infinite ∨
      (∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ n : ℕ, Tendsto (fun k => (f (u k) - g (u k))/(u k)^n) atTop (𝓝 0)) ∨ {u : ℝ | 0 < u ∧ H μ u = H ν u}.Infinite) →
    let α := ∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i)
    let β := ∑ j, ENNReal.ofReal (q j) • Measure.dirac (y j)
    (∃ a : ℝ≥0, IsLeast (Set.range b) a ∧ IsLeast (Set.range c) a ∧
      (∑ i, if b i = a then p i else 0) = ∑ j, if c j = a then q j else 0) ∧
    (∀ a : ℝ≥0, (∀ i, b i = a) →
      (∀ j, c j = a) ∧
      (∃ d η : ℝ, (η = 1 ∨ η = -1) ∧ β = α.map (fun x => d+η*x)) ∧
      (∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x))) := by
  let A : Mix m := ⟨p,x,b,hp,hp'⟩
  let B : Mix n := ⟨q,y,c,hq,hq'⟩
  have hi : Integrable (fun x : ℝ => x^2) μ := by rw [hm]; exact A.second
  have hj : Integrable (fun x : ℝ => x^2) ν := by rw [hn]; exact B.second
  have Xc : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  have Yc : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (Xc.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (Yc.formula s).2
  rw [hf,hg]
  intro D H f g h
  have he : {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Infinite := by
    rcases h with h|⟨u,hu,ht,h⟩|h
    · exact h
    · have hl : Filter.map u atTop ≤ 𝓝[>] (0:ℝ) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hu⟩
      have R : Nonempty (Representation μ) := by rw [hm]; exact ⟨A.representation⟩
      have S : Nonempty (Representation ν) := by rw [hn]; exact ⟨B.representation⟩
      exact Mix.infinite_of_flat R.some S.some hl (fun k => tendsto_map'_iff.mpr (h k))
    · exact mmse_infinite_of_entropy hi hj h
  rw [hm,hn] at he ⊢
  change {s : ℝ | 0 < s ∧ mmse A.law s = mmse B.law s}.Infinite at he
  obtain ⟨ha,hw⟩ := A.minimum_infinite B he
  refine ⟨⟨A.minVariance,⟨A.minVariance_attained,?_⟩,?_,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact A.minVariance_le i
  · rw [ha]
    refine ⟨B.minVariance_attained,?_⟩
    rintro _ ⟨i,rfl⟩
    exact B.minVariance_le i
  · change A.varianceMass A.minVariance = B.varianceMass A.minVariance
    exact hw.trans (congrArg B.varianceMass ha.symm)
  · intro a H
    exact A.common_infinite B H he

end MMSE
