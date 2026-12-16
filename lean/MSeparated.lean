import MExponent

/-! # Atomicity and countability forced by exponential decay -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

namespace Spaced
variable (hd : 0 < d) (H : Spaced μ d)
include hd H

omit [IsProbabilityMeasure μ] in
lemma countable : μ.support.Countable := by
  have hp : μ.support.PairwiseDisjoint (fun x => win x (d/2)) := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hl,hr⟩ := hz
    obtain ⟨hl',hr'⟩ := hz'
    rcases hne.lt_or_gt with h|h
    · linarith [H _ hx _ hy h]
    linarith [H _ hy _ hx h]
  exact hp.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun x _ => ⟨x,by constructor <;> linarith⟩)

omit [IsProbabilityMeasure μ] in
lemma atom (hx : x ∈ μ.support) : 0 < μ {x} := by
  have h1 : 0 < μ (win x d) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Ioo_mem_nhds (by linarith) (by linarith))
  refine lt_of_lt_of_le h1 (measure_mono_ae ?_)
  filter_upwards [Measure.support_mem_ae (μ:=μ)] with y hy
  intro hv
  rcases lt_trichotomy x y with hl|rfl|hl
  · exact False.elim (by linarith [H _ hx _ hy hl,hv.2])
  · exact rfl
  exact False.elim (by linarith [H _ hy _ hx hl,hv.1])
end Spaced

theorem exponential_separation (hi : Integrable (fun x : ℝ => x^2) μ)
    (hd : 0 < d) (hC : ∃ᶠ s : ℝ in atTop, mmse μ s ≤ c*Real.exp (-s*(d^2/8))) :
    μ.support.Countable ∧ (∀ x ∈ μ.support, 0 < μ {x}) ∧
      ∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → d ≤ y-x := by
  have h := spaced_of_bound hi hC
  exact ⟨h.countable hd,fun _ hx => h.atom hd hx,h⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

theorem sparse_separation (hX : Measurable X) (hZ : Measurable Z)
    (hx : HasLaw X μ P) (hz : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X Z P)
    (hi : Integrable (fun x : ℝ => x^2) μ) (hd : 0 < d)
    (hC : ∃ᶠ s : ℝ in atTop,
      (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √s*X ω + Z ω) inferInstance] ω)^2 ∂P) ≤
        c*Real.exp (-s*(d^2/8))) :
    μ.support.Countable ∧ (∀ x ∈ μ.support, 0 < μ {x}) ∧
      ∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → d ≤ y-x := by
  have C : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  apply exponential_separation (c:=c) hi hd
  exact hC.mono fun s hv => ((C.formula s).2.symm.trans_le hv)


end MMSE
