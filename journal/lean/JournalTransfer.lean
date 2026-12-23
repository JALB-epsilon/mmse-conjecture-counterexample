import NClass
import UContinuity
import NWEq
import NWAnalytic

/-! # Theorem 1.4 for every `s ≥ 0`, and the remark that it holds for all laws that satisfy Lemma 10.1

The structure `Representation` consists of the integral formula for the MMSE and of the conclusion of
Lemma 10.1. Agreement to infinite order at zero is treated in `Representation.flat_global`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace MMSE.SamplingLaw.Representation

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Agreement on a bounded infinite set of positive numbers implies agreement everywhere. -/
theorem bounded_samples (R : Representation μ) (S : Representation ν) {A : Set ℝ}
    (hA : A.Infinite) (hb : BddAbove A) (hp : A ⊆ Ioi 0) (h : ∀ s ∈ A, mmse μ s = mmse ν s) :
    ∀ s : ℝ, 0 < s → mmse μ s = mmse ν s := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨a, ha, hacc⟩ := hA.exists_accPt_of_subset_isCompact (isCompact_Icc (a := 0) (b := b))
    fun x hx => ⟨(hp hx).le, hb hx⟩
  rcases ha.1.eq_or_lt with rfl | h0
  · have : (𝓝[≠] (0:ℝ) ⊓ 𝓟 A).NeBot := hacc
    have hl : 𝓝[≠] (0:ℝ) ⊓ 𝓟 A ≤ 𝓝[>] 0 :=
      inf_le_inf nhdsWithin_le_nhds (principal_mono.mpr hp)
    refine R.flat_global S hl fun n => tendsto_const_nhds.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self A)] with s hs
    rw [h s hs, sub_self, zero_div]
  · have hf : AnalyticOnNhd ℝ (mmse μ) (Ioi 0) := fun x hx => R.analytic hx
    have hg : AnalyticOnNhd ℝ (mmse ν) (Ioi 0) := fun x hx => S.analytic hx
    refine hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Ioi h0 ?_
    rw [frequently_nhdsWithin_iff]
    exact (accPt_iff_frequently.mp hacc).mono fun x hx => ⟨h x hx.2, hx.1⟩

#print axioms bounded_samples
end MMSE.SamplingLaw.Representation

namespace MMSE.SamplingLaw

/-- The MMSE is continuous on the whole half-line, so that equality for `s > 0` includes `s = 0`. -/
theorem eq_nonneg {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : Integrable (fun x : ℝ => x ^ 2) μ) (hj : Integrable (fun x : ℝ => x ^ 2) ν)
    (h : ∀ s : ℝ, 0 < s → mmse μ s = mmse ν s) : ∀ s : ℝ, 0 ≤ s → mmse μ s = mmse ν s := by
  intro s hs
  rcases hs.eq_or_lt with rfl | hs
  · have hf := ((Inverse.mmse_continuous hi).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hg := ((Inverse.mmse_continuous hj).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine tendsto_nhds_unique hf (hg.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (h s hs).symm
  · exact h s hs

end MMSE.SamplingLaw

namespace MMSE
open SamplingLaw
open scoped Real NNReal ENNReal

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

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

/-- Theorem 1.4. For compactly supported laws and finite Gaussian mixtures, agreement to infinite
order at zero, or agreement on a bounded infinite set, implies equality for every `s ≥ 0`. -/
theorem agreement_at_zero :
    let K := fun ρ : Measure ℝ => IsCompact ρ.support ∨
      ∃ (m : ℕ) (w x : Fin m → ℝ) (b : Fin m → ℝ≥0),
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        ρ = ∑ i, ENNReal.ofReal (w i) • gaussianReal (x i) (b i)
    K μ → K ν →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    ((∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ n : ℕ, Tendsto (fun k => (f (u k) - g (u k))/(u k)^n) atTop (𝓝 0)) ∨
      ∃ S : Set ℝ, S.Infinite ∧ BddAbove S ∧ S ⊆ Ioi 0 ∧ ∀ s ∈ S, f s = g s) →
    ∀ s : ℝ, 0 ≤ s → f s = g s := by
  intro K hμ hν f g h
  have lift : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], K ρ → Integrable (fun x : ℝ => x^2) ρ := by
    rintro ρ _ (hc|⟨m,w,x,b,hp,ht,rfl⟩)
    · exact CompactLaw.compact_int hc (by fun_prop)
    · exact Mix.second ⟨w,x,b,hp,ht⟩
  have hi := lift μ hμ
  have hj := lift ν hν
  have hf : f = mmse μ := funext fun s => ((⟨hx,hz,hind,hX,hZ,hi⟩ : Channel P X Z μ).formula s).2
  have hg : g = mmse ν := funext fun s => ((⟨hy,hw,hind',hY,hW,hj⟩ : Channel Q Y W ν).formula s).2
  have hp : ∀ s > 0, f s = g s := bounded_transfer hX hZ hx hz hind hY hW hy hw hind' hμ hν h
  rw [hf, hg] at hp ⊢
  exact eq_nonneg hi hj hp

#print axioms SamplingLaw.eq_nonneg
#print axioms agreement_at_zero
end MMSE
