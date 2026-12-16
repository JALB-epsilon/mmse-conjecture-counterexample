import HFinite

/-! # A finite order depending only on the number of sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

/-- With a fixed bound on the number of atoms, a single algebraic order
of accuracy along any sequence tending to zero suffices. -/
theorem uniform_accuracy (m : ℕ) : ∃ N : ℕ,
    ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.support.Finite → ν.support.Finite → μ.support.ncard ≤ m → ν.support.ncard ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Z : Ω → ℝ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {Y W : Ξ → ℝ}, Measurable X → Measurable Z → HasLaw X μ P →
        HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P → Measurable Y → Measurable W →
        HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝[>] 0 →
      Tendsto (fun s : ℝ => (f s-g s)/s^N) l (𝓝 0) →
      ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  obtain ⟨N,hN⟩ := Uniform.finite_order m
  refine ⟨N,?_⟩
  intro μ ν _ _ hμ hν hm hn Ω _ P _ X Z Ξ _ Q _ Y W hX hZ hx hz hind hY hW hy hw hind'
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hν⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  exact hN μ ν hμ hν hm hn

/-- The leading low-SNR power has a uniform upper bound on every finite alphabet size. -/
theorem bounded_power (m : ℕ) : ∃ N : ℕ,
    ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.support.Finite → ν.support.Finite → μ.support.ncard ≤ m → ν.support.ncard ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Z : Ω → ℝ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {Y W : Ξ → ℝ}, Measurable X → Measurable Z → HasLaw X μ P →
        HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P → Measurable Y → Measurable W →
        HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    ¬ (∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x)) →
      ∃ j ≤ N, ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun s : ℝ => (f s-g s)/s^j) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨N,hN⟩ := uniform_leading m
  refine ⟨N,?_⟩
  intro μ ν _ _ hμ hν hm hn Ω _ P _ X Z Ξ _ Q _ Y W hX hZ hx hz hind hY hW hy hw hind'
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hν⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  exact hN μ ν hμ hν hm hn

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

/-- Exact samples at arbitrarily large SNRs identify a finite input even
among unrestricted compactly supported competitors. -/
theorem compact_unbounded (hμ : μ.support.Finite) (hk : IsCompact ν.support) :
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∃ᶠ s : ℝ in atTop, f s = g s) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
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
  · intro he
    obtain ⟨d,hd,H⟩ := finite_separated hμ.coe_toFinset.symm
    have h : closeExp (mmse μ) (mmse ν) (rate d) :=
      ⟨0,le_rfl,he.mono fun s hs => by simp [hs]⟩
    have J := h.separated (finite_second hμ) hj H hd le_rfl
    apply finite_law_infinite hμ (J.compact_finite hd hk)
    intro hf
    obtain ⟨b,hb⟩ := hf.bddAbove
    obtain ⟨s,hs,hb'⟩ := (he.and_eventually (eventually_gt_atTop (max b 0))).exists
    exact (max_lt_iff.mp hb').1.not_ge (hb
      (show s ∈ {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s} from ⟨(max_lt_iff.mp hb').2,hs⟩))
  intro hc
  exact (Eventually.of_forall (congrFun (finite_invariant hμ hc))).frequently
end MMSE
