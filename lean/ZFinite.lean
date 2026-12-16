import ZCompact

/-! # Identification of every finite input from low-SNR MMSE -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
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

/-- Two finite input distributions are determined up to translation and reflection. -/
theorem finite_conjecture (hμ : μ.support.Finite) (hν : ν.support.Finite) :
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∀ s > 0, f s = g s) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hν⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  constructor
  · exact fun h => Low.near_zero hμ hν
      (((show ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0 from self_mem_nhdsWithin).mono fun _ hs => h _ hs).frequently)
  intro hc s _
  exact congrFun (finite_invariant hμ hc) s

/-- Arbitrary positive samples accumulating at zero suffice. -/
theorem finite_identification (hμ : μ.support.Finite) (hν : ν.support.Finite) :
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∃ᶠ s : ℝ in 𝓝[>] 0, f s = g s) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hν⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  constructor
  · exact Low.near_zero hμ hν
  intro hc
  exact (Eventually.of_forall (congrFun (finite_invariant hμ hc))).frequently

/-- Agreement through every order along the same filter suffices. -/
theorem finite_accuracy (hμ : μ.support.Finite) (hν : ν.support.Finite)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) :
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∀ n : ℕ, Tendsto (fun s : ℝ => (f s - g s)/s^n) l (𝓝 0)) ↔
    ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hν⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  constructor
  · exact Low.finite_flat hμ hν hl
  intro hc n
  rw [finite_invariant hμ hc]
  simp

/-- A compact competitor reduces to a finite one from any unbounded sequence
of exact samples. Identification then only needs a sequence tending to zero. -/
theorem compact_competitor (hμ : μ.support.Finite) (hk : IsCompact ν.support) :
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∃ᶠ s : ℝ in 𝓝[>] 0, f s = g s) ∧ (∃ᶠ s : ℝ in atTop, f s = g s) ↔
    ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  have hj : Integrable (fun x : ℝ => x^2) ν := by
    have hi : IntegrableOn (fun x : ℝ => x^2) ν.support ν :=
      (show Continuous (fun x : ℝ => x^2) by fun_prop).continuousOn.integrableOn_compact hk
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (s:=ν.support) (Measure.support_mem_ae (μ:=ν))] at hi
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  constructor
  · exact fun ⟨h,k⟩ => finite_against_compact hμ hk h k
  intro hc
  rw [finite_invariant hμ hc]
  exact ⟨(Eventually.of_forall fun _ => rfl).frequently,(Eventually.of_forall fun _ => rfl).frequently⟩

end MMSE
