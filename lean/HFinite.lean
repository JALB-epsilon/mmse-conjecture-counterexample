import HXIntervals
import HBFinite
import HUBasis
import HCTConclusion

/-! # Sharp identification on every infinite set of positive SNRs -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}

theorem finite_law_resolution (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (hn : ¬ congruent μ ν) :
    (∃ H : ℝ, 0 < H ∧ Horizon.Leading (fun s => mmse μ s - mmse ν s) H) ∧
    {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Finite :=
  High.sharp_finite hμ hν hn (P:=fun j => j = 0 ∨ Odd j)
    (((Horizon.finite_expand hμ Horizon.halves Horizon.tails).sub
      (Horizon.finite_expand hν Horizon.halves Horizon.tails)).alternative)

theorem finite_law_infinite (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (h : {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Infinite) : congruent μ ν := by
  by_contra hn
  exact h (finite_law_resolution hμ hν hn).2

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

/-- Any infinite subset of the positive SNRs determines every finite law
up to translation and reflection. -/
theorem infinite_samples (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (S : Set ℝ) (hS : S.Infinite) (hp : S ⊆ Ioi 0) :
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∀ s ∈ S, f s = g s) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hν⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  constructor
  · exact fun h => finite_law_infinite hμ hν (hS.mono fun s hs => ⟨hp hs,h s hs⟩)
  exact fun hc s _ => congrFun (finite_invariant hμ hc) s

/-- The first nonzero term at each end of the SNR axis and the finite-intersection theorem. -/
theorem finite_two_limits (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (hn : ¬ (∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x))) :
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∃ j : ℕ, ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun s : ℝ => (f s-g s)/s^j) (𝓝[>] 0) (𝓝 c)) ∧
    (∃ H : ℝ, 0 < H ∧ ∃ k : ℕ, (k = 0 ∨ Odd k) ∧ ∃ C : ℝ, C ≠ 0 ∧
      Tendsto (fun s : ℝ => (√s)^k * Real.exp (s*H) * (f s-g s)) atTop (𝓝 C)) ∧
    {s : ℝ | 0 < s ∧ f s = g s}.Finite := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hν⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  exact ⟨finite_leading hμ hν hn,finite_law_resolution hμ hν hn⟩

omit hY hW hy hw hind' in
/-- Real analyticity of the finite-channel risk throughout the positive SNR axis. -/
theorem finite_positive_analytic (hμ : μ.support.Finite) (hs : 0 < s) :
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    AnalyticAt ℝ f s := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  rw [hf]
  exact finite_analytic hμ hs

end MMSE
