import MDistance

/-! # Exact reconstruction at each exponential resolution -/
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

/-- A local description of the data that can be resolved at precision T.
The estimate along an unbounded sequence propagates to all nonnegative SNRs. -/
theorem resolution_B (hT : 0 < T) :
    let E := fun (ρ : Measure ℝ) (d : ℝ) => {z : ℝ × ℝ | ∃ e : ℝ × ℝ,
      (e.1 ∈ ρ.support ∧ e.2 ∈ ρ.support ∧ e.1 < e.2 ∧
       ∀ t ∈ ρ.support, e.1 < t → t < e.2 → False) ∧ e.2-e.1 = d ∧
      ((ρ.real {e.1} = z.1 ∧ ρ.real {e.2} = z.2) ∨
       (ρ.real {e.1} = z.2 ∧ ρ.real {e.2} = z.1))}
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    ((∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ s : ℝ in atTop, |f s-g s| ≤ C*Real.exp (-s*T)) ↔
      ∀ d : ℝ, d^2/8 < T → E μ d = E ν d) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, |f s-g s| ≤ C*Real.exp (-s*T)) ↔
      ∀ d : ℝ, d^2/8 < T → E μ d = E ν d) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hfX⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hfY⟩
  have g : Generic μ := ⟨hfX,haX,hlX⟩
  have g' : Generic ν := ⟨hfY,haY,hlY⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  change let E := pairs
         let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
         let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
         (closeExp f g T ↔ ∀ d, rate d < T → E μ d = E ν d) ∧
           (allExp f g T ↔ ∀ d, rate d < T → E μ d = E ν d)
  rw [hf,hg]
  simpa only [edgeData_eq_iff] using g.invariants g' hT

/-- The first gap at which the endpoint data differ gives the exact
logarithmic rate of the discrepancy for noncongruent generic laws. -/
theorem distance_B (hn : ¬ ∃ b c : ℝ, (c = 1 ∨ c = -1) ∧ ν = μ.map (fun x => b+c*x)) :
    let E := fun (ρ : Measure ℝ) (d : ℝ) => {z : ℝ × ℝ | ∃ e : ℝ × ℝ,
      (e.1 ∈ ρ.support ∧ e.2 ∈ ρ.support ∧ e.1 < e.2 ∧
       ∀ t ∈ ρ.support, e.1 < t → t < e.2 → False) ∧ e.2-e.1 = d ∧
      ((ρ.real {e.1} = z.1 ∧ ρ.real {e.2} = z.2) ∨
       (ρ.real {e.1} = z.2 ∧ ρ.real {e.2} = z.1))}
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    ∃ d : ℝ, 0 < d ∧ IsLeast {a | E μ a ≠ E ν a} d ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, |f s-g s| ≤ C*Real.exp (-s*(d^2/8))) ∧
      (∀ᶠ s : ℝ in atTop, f s ≠ g s) ∧
      Tendsto (fun s : ℝ => -Real.log |f s-g s|/s) atTop (𝓝 (d^2/8)) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hfX⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hfY⟩
  have g : Generic μ := ⟨hfX,haX,hlX⟩
  have g' : Generic ν := ⟨hfY,haY,hlY⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  change let E := pairs
         let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
         let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
         ∃ d, 0 < d ∧ IsLeast {a | E μ a ≠ E ν a} d ∧ allExp f g (rate d) ∧
           (∀ᶠ s : ℝ in atTop, f s ≠ g s) ∧
           Tendsto (fun s : ℝ => -Real.log |f s-g s|/s) atTop (𝓝 (rate d))
  rw [hf,hg]
  exact g.distance g' hn


end MMSE
