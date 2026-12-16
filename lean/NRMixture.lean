import NRIdentification
import NCRepresentation

/-! # Gaussian mixture identification and the finite-reference case -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace Mix

variable {n : ℕ} (B : Mix n) {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma finite_dimension (hμ : μ.support.Finite) :
    Tendsto (fun s => s * mmse μ s) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact hr.trans_le (mul_nonneg hs (mmse_nonneg μ s))
  intro r hr
  apply dimension_upper (finite_second hμ) hμ.toFinset
  have hz : μ μ.supportᶜ = 0 := Measure.support_mem_ae
  simpa [measureReal_def, hz] using hr

lemma residual_zero : B.residual 0 = B := by
  simp [residual]

/-- A Gaussian mixture agreeing with a finite law at infinitely many positive
parameters is itself purely atomic and congruent to that law. -/
theorem finite_infinite (hμ : μ.support.Finite)
    (h : {s : ℝ | 0 < s ∧ mmse μ s = mmse B.law s}.Infinite) :
    (∀ j, B.b j = 0) ∧ congruent μ B.law := by
  obtain ⟨R⟩ := compact_representation hμ.isCompact
  have hd := B.residual_dimension (a:=0) (fun _ => bot_le)
  rw [B.residual_zero] at hd
  have he := dimension_eq_of_infinite R B.representation (finite_dimension hμ) hd h
  have hb : ∀ j, B.b j = 0 := B.varianceMass_eq_one.mp (by linarith)
  refine ⟨hb,finite_law_infinite hμ ?_ h⟩
  rw [B.law_mixing hb]
  exact B.mixing_finite

theorem finite_flat (hμ : μ.support.Finite)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] (0:ℝ))
    (h : ∀ k : ℕ, Tendsto (fun s => (mmse μ s - mmse B.law s)/s^k) l (𝓝 0)) :
    (∀ j, B.b j = 0) ∧ congruent μ B.law := by
  obtain ⟨R⟩ := compact_representation hμ.isCompact
  exact B.finite_infinite hμ (infinite_of_flat R B.representation hl h)

variable {m : ℕ} {a : ℝ≥0} {E : Set ℝ}

theorem minimum_samples (A : Mix m) (B : Mix n) (he : E.Infinite) (hp : E ⊆ Ioi 0)
    (h : ∀ s ∈ E, mmse A.law s = mmse B.law s) :
    A.minVariance = B.minVariance ∧
      A.varianceMass A.minVariance = B.varianceMass B.minVariance :=
  A.minimum_infinite B (he.mono fun s hs => ⟨hp hs,h s hs⟩)

/-- Exact agreement on any infinite positive sample set is equivalent to a
common variance and congruent laws of the means. -/
theorem common_samples (A : Mix m) (B : Mix n) (ha : ∀ i, A.b i = a)
    (he : E.Infinite) (hp : E ⊆ Ioi 0) :
    (∀ s ∈ E, mmse A.law s = mmse B.law s) ↔
      (∀ j, B.b j = a) ∧ congruent A.mixing B.mixing := by
  constructor
  · intro h
    obtain ⟨hb,hm,_⟩ := A.common_infinite B ha (he.mono fun s hs => ⟨hp hs,h s hs⟩)
    exact ⟨hb,hm⟩
  rintro ⟨hb,hm⟩ s hs
  rw [A.residual_iff B (fun i => (ha i).ge) (fun j => (hb j).ge) (hp hs),
    A.residual_mixing ha, B.residual_mixing hb, finite_invariant A.mixing_finite hm]

theorem finite_samples (hμ : μ.support.Finite) (he : E.Infinite) (hp : E ⊆ Ioi 0) :
    (∀ s ∈ E, mmse μ s = mmse B.law s) ↔ congruent μ B.law :=
  ⟨fun h => (B.finite_infinite hμ (he.mono fun s hs => ⟨hp hs,h s hs⟩)).2,
    fun h s _ => congrFun (finite_invariant hμ h) s⟩

end Mix

end SamplingLaw

end MMSE
