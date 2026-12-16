import MIsolatedA

/-! # Identification from arbitrary unbounded SNR samples at an isolated distance -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B T : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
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

/-- A gap in the set of distances immediately above the reference spacing
permits arbitrary unbounded samples. -/
theorem isolated_A (hd : 0 < d) (hμ : μ.support = {a,a+d} ∨
      ∃ m : ℕ, 0 < m ∧ μ.support = {x | ∃ i : ℕ, i < m ∧ x = a+i*d} ∧
        ∀ x ∈ μ.support, μ.real {x} = (m:ℝ)⁻¹)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (ho : ∃ b : ℝ, d < b ∧ ∀ x ∈ ν.support, ∀ y ∈ ν.support, d < y-x → b ≤ y-x)
    (ht : d^2/8 < T)
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ s : ℝ in atTop, |(∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) -
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)| ≤ C*Real.exp (-s*T)) :
    (∀ s : ℝ, 0 ≤ s → (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) ≤ (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) ∧
    (∀ s : ℝ, 0 ≤ s → (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q) ≤ (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) → ∃ c η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => c+η*x)) := by
  have U := reference_of hd hμ
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,U.finite⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  obtain ⟨C,hC,he⟩ := he
  have hh : closeExp (mmse μ) (mmse ν) T := by
    refine ⟨C,hC,he.mono fun s hs => ?_⟩
    rw [←(A.formula _).2,←(B.formula _).2]
    exact hs
  obtain ⟨hl,hr⟩ := isolated_extremal U hd hj ho hh ht
  exact ⟨fun s hs => (A.formula s).2.trans_le ((hl s hs).trans_eq (B.formula s).2.symm),
    fun s hs hv => hr s hs ((B.formula s).2.symm.trans_le (hv.trans_eq (A.formula s).2))⟩

/-- The only obstruction to this proof at arbitrary samples consists of
competitor gaps accumulating immediately above the reference spacing. -/
theorem accumulation_A (hd : 0 < d) (hμ : μ.support = {a,a+d} ∨
      ∃ m : ℕ, 0 < m ∧ μ.support = {x | ∃ i : ℕ, i < m ∧ x = a+i*d} ∧
        ∀ x ∈ μ.support, μ.real {x} = (m:ℝ)⁻¹)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (he : ∃ᶠ s : ℝ in atTop, (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) = (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q))
    (hn : ¬ ∃ c η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => c+η*x)) :
    (∀ x ∈ ν.support, ∀ y ∈ ν.support, x < y → d ≤ y-x) ∧
    (∀ b : ℝ, d < b → ∃ x ∈ ν.support, ∃ y ∈ ν.support, d < y-x ∧ y-x < b) := by
  have U := reference_of hd hμ
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,U.finite⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hh := he.mono fun s hs => (A.formula s).2.symm.trans (hs.trans (B.formula s).2)
  refine ⟨transfer U.finite hj hd (U.spaced hd) hh,fun b hb => ?_⟩
  by_contra! ho
  exact hn (isolated_exact U hd hj ⟨b,hb,ho⟩ hh)

/-- No assumptions on the finite competitor's masses or arrangement. -/
theorem finite_A (hd : 0 < d) (hμ : μ.support = {a,a+d} ∨
      ∃ m : ℕ, 0 < m ∧ μ.support = {x | ∃ i : ℕ, i < m ∧ x = a+i*d} ∧
        ∀ x ∈ μ.support, μ.real {x} = (m:ℝ)⁻¹)
    (hf : ν.support.Finite)
    (he : ∃ᶠ s : ℝ in atTop, (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) = (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) :
    ∃ c η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => c+η*x) := by
  have hj := finite_second hf
  have U := reference_of hd hμ
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,U.finite⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  exact isolated_exact U hd hj (finite_isolated hf d) (he.mono fun s hs =>
    (A.formula s).2.symm.trans (hs.trans (B.formula s).2))


end MMSE
