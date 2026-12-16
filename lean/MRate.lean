import MEstimate

/-! # Every unbounded sample sequence determines the support gap -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

lemma transfer (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) (hd : 0 < d) (H : Spaced μ d)
    (he : ∃ᶠ s : ℝ in atTop, mmse μ s = mmse ν s) : Spaced ν d := by
  apply spaced_of_bound (c:=tailMass d) hj
  exact (he.and_eventually (eventually_ge_atTop 1)).mono
    fun _ hh => hh.1.symm.trans_le (H.upper hi hd hh.2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

variable (hX : Measurable X) (hZ : Measurable Z)
    (hx : HasLaw X μ P) (hz : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X Z P)
    (hi : Integrable (fun x : ℝ => x^2) μ)
include hX hZ hx hz hind hi

theorem gap_iff (hd : 0 < d) :
    (∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → d ≤ y-x) ↔
      (∃ c : ℝ, ∃ᶠ s : ℝ in atTop, (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) ≤ c*Real.exp (-s*(d^2/8))) := by
  have C : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  constructor
  · intro H
    refine ⟨tailMass d,Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop 1] with s hs
    exact (C.formula s).2.trans_le (Spaced.upper H hi hd hs)
  rintro ⟨c,hc⟩
  exact (sparse_separation hX hZ hx hz hind hi hd hc).2.2

theorem exponential_bound (hd : 0 < d)
    (H : ∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → d ≤ y-x) :
    ∃ c : ℝ, ∀ s : ℝ, 1 ≤ s → (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) ≤ c*Real.exp (-s*(d^2/8)) := by
  have C : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  exact ⟨tailMass d,fun s hs => (C.formula s).2.trans_le (Spaced.upper H hi hd hs)⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {Y W : Ξ → ℝ}
    (hY : Measurable Y) (hW : Measurable W)
    (hy : HasLaw Y ν Q) (hw : HasLaw W (gaussianReal 0 1) Q) (hind' : IndepFun Y W Q)
    (hj : Integrable (fun x : ℝ => x^2) ν)
include hY hW hy hw hind' hj

theorem same_gaps (he : ∃ᶠ s : ℝ in atTop, (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) =
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) :
    ∀ d : ℝ, 0 < d →
      ((∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → d ≤ y-x) ↔
      (∀ x ∈ ν.support, ∀ y ∈ ν.support, x < y → d ≤ y-x)) := by
  have C : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  have D : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hm : ∃ᶠ s : ℝ in atTop, mmse μ s = mmse ν s :=
    he.mono fun s h => (C.formula s).2.symm.trans (h.trans (D.formula s).2)
  exact fun _ hd => ⟨fun H => transfer hi hj hd H hm,
    fun H => transfer hj hi hd H (hm.mono fun _ h => h.symm)⟩


end MMSE
