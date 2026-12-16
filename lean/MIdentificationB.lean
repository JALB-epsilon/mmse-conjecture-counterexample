import MGeneric

/-! # Identification of generic finite distributions from unbounded SNR samples -/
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
variable (hfX : μ.support.Finite)
    (haX : Set.InjOn (fun x => μ.real {x}) μ.support)
    (hlX : Set.InjOn (fun e : ℝ × ℝ =>
      (e.2-e.1,|Real.log (μ.real {e.1}/μ.real {e.2})|))
      {e | e.1 ∈ μ.support ∧ e.2 ∈ μ.support ∧ e.1 < e.2 ∧
        ∀ t ∈ μ.support, e.1 < t → t < e.2 → False})
include hfX haX hlX
variable (hfY : ν.support.Finite)
    (haY : Set.InjOn (fun x => ν.real {x}) ν.support)
    (hlY : Set.InjOn (fun e : ℝ × ℝ =>
      (e.2-e.1,|Real.log (ν.real {e.1}/ν.real {e.2})|))
      {e | e.1 ∈ ν.support ∧ e.2 ∈ ν.support ∧ e.1 < e.2 ∧
        ∀ t ∈ ν.support, e.1 < t → t < e.2 → False})
include hfY haY hlY

/-- Every unbounded sequence suffices. Gaps may repeat. -/
theorem identification_B (he : ∃ᶠ s : ℝ in atTop, (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) =
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) :
    ∃ b c : ℝ, (c = 1 ∨ c = -1) ∧ ν = μ.map (fun x => b+c*x) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hfX⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hfY⟩
  have g : Generic μ := ⟨hfX,haX,hlX⟩
  have g' : Generic ν := ⟨hfY,haY,hlY⟩
  exact g.exact g' (he.mono fun s hs =>
    (A.formula s).2.symm.trans (hs.trans (B.formula s).2))

/-- Exponential accuracy need only resolve the longest consecutive gap of
the nonconstant reference. There is no prescribed upper bound on rival gaps. -/
theorem precision_B (hu : x ∈ μ.support) (hv : z ∈ μ.support) (ho : x < z)
    (ht : ∀ l ∈ μ.support, ∀ r ∈ μ.support, l < r →
      (∀ t ∈ μ.support, l < t → t < r → False) → (r-l)^2/8 < T)
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ s : ℝ in atTop, |(∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) -
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)| ≤ C*Real.exp (-s*T)) :
    ∃ b c : ℝ, (c = 1 ∨ c = -1) ∧ ν = μ.map (fun x => b+c*x) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hfX⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hfY⟩
  have g : Generic μ := ⟨hfX,haX,hlX⟩
  have g' : Generic ν := ⟨hfY,haY,hlY⟩
  obtain ⟨C,hC,he⟩ := he
  refine g.identify g' hu hv ho (T:=T) ?_ ⟨C,hC,he.mono ?_⟩
  · intro e hh
    exact ht e.1 hh.1 e.2 hh.2.1 hh.2.2.1 hh.2.2.2
  intro s hs
  rw [←(A.formula s).2,←(B.formula s).2]
  exact hs


end MMSE
