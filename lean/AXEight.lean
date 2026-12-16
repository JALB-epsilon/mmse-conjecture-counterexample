import AZDesign

/-! # Open failure of eight samples and the sharp generic threshold -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


/-- There is a nonempty open family of strictly increasing positive eight-tuples
that fail to distinguish two inequivalent three-site laws. The laws may be
confined to an arbitrary prescribed neighborhood of the origin. -/
theorem three_site_bad_eight_open {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ V : Set (Fin 8 → ℝ), IsOpen V ∧ V.Nonempty ∧
      ∀ t ∈ V, (∀ i, 0 < t i) ∧ StrictMono t ∧
      ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
        μ.support ⊆ U ∧ ν.support ⊆ U ∧ ¬congruent μ ν ∧
        ∀ i, mmse μ (t i) = mmse ν (t i) :=
  Three.Sharp.ambiguous_open hU

namespace Three.Sharp

lemma meets_open {k : ℕ} {p : (Fin k → ℝ) → Prop} {U : Set (Fin k → ℝ)}
    (ho : IsOpen U) (hu : U.Nonempty) (h : ∀ᵐ t, p t) : ∃ t ∈ U, p t := by
  by_contra! hn
  exact (ho.measure_pos volume hu).ne'
    (measure_mono_null (show U ⊆ {t | ¬p t} from fun t ht => hn _ ht) (ae_iff.mp h))

lemma ordered_positive (k : ℕ) :
    ∃ V : Set (Fin k → ℝ), IsOpen V ∧ V.Nonempty ∧
      ∀ t ∈ V, (∀ i, 0 < t i) ∧ StrictMono t := by
  let x : Fin k → ℝ := fun i => (i.val:ℝ)+1
  have h₁ : ∀ᶠ t in 𝓝 x, ∀ i, 0 < t i := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (show 0 < x i by unfold x; positivity))
  have h₂ : ∀ᶠ t in 𝓝 x, StrictMono t := by
    simp only [StrictMono,eventually_all]
    intro i j h
    have he : x i < x j := by
      dsimp [x]
      exact add_lt_add_left (Nat.cast_lt.mpr h) 1
    exact (isOpen_lt (continuous_apply i) (continuous_apply j)).mem_nhds he
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp (h₁.and h₂)
  exact ⟨V,ho,⟨x,hv⟩,fun _ h => hV h⟩

end Three.Sharp

/-- Even for inputs with exactly three sites in a fixed neighborhood of zero,
almost-everywhere recovery from increasing designs requires nine samples. -/
theorem three_site_generic_lower_bound {k : ℕ} {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ))
    (h : ∀ᵐ t : Fin k → ℝ, (∀ i, 0 < t i) → StrictMono t →
      ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ.support.Finite → ν.support.Finite → μ.support.ncard = 3 → ν.support.ncard = 3 →
        μ.support ⊆ U → ν.support ⊆ U →
        (∀ i, mmse μ (t i) = mmse ν (t i)) → congruent μ ν) :
    9 ≤ k := by
  by_contra! hk
  by_cases h₈ : k = 8
  · subst k
    obtain ⟨V,ho,hv,hV⟩ := three_site_bad_eight_open hU
    obtain ⟨t,ht,he⟩ := Three.Sharp.meets_open ho hv h
    obtain ⟨hp,hm,μ,ν,hμ,hν,hf,hg,hn,hq,ha,hb,hd,hs⟩ := hV t ht
    exact hd (he hp hm μ ν hf hg hn hq ha hb hs)
  obtain ⟨V,ho,hv,hV⟩ := Three.Sharp.ordered_positive k
  obtain ⟨t,ht,he⟩ := Three.Sharp.meets_open ho hv h
  obtain ⟨hp,hm⟩ := hV t ht
  obtain ⟨μ,ν,hμ,hν,hf,hg,hn,hq,ha,hb,hd,hs⟩ := three_site_samples (by omega) hp hU
  exact hd (he hp hm μ ν hf hg hn hq ha hb hs)

/-- The least number of samples giving simultaneous identifiability of all
priors on at most three sites for almost every positive design is nine. -/
theorem three_site_generic_threshold (k : ℕ) :
    (∀ᵐ t : Fin k → ℝ, (∀ i, 0 < t i) →
      ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ.support.Finite → ν.support.Finite → μ.support.ncard ≤ 3 → ν.support.ncard ≤ 3 →
        (∀ i, mmse μ (t i) = mmse ν (t i)) → congruent μ ν) ↔ 9 ≤ k := by
  constructor
  · intro h
    refine three_site_generic_lower_bound univ_mem ?_
    filter_upwards [h] with t ht
    exact fun hp _ μ ν _ _ hf hg hn hm _ _ => ht hp μ ν hf hg hn.le hm.le
  exact fun hk => Sampling.simultaneous (n:=2) (m:=2) (by omega)



namespace Three.Sharp

open Design

lemma scales {x : Nine} {A : Chart first (base (trunk x))}
    {B : Chart Design.second (base (trunk x))} {a b : ℝ} {t : Eight}
    (h : Solves A B (fun _ => True) a b t) (ha : 0 < a) {d : ℝ} (hd : 0 < d) :
    Ambiguous univ (fun i => d*t i) := by
  have hc := Real.sqrt_pos.mpr (inv_pos.mpr hd)
  refine Solves.laws (A:=A) (B:=B) (b:=b) ?_ ha hc
  rw [show dilation (√(d⁻¹)) (fun i => d*t i) = t by
    ext i
    rw [dilation,Real.sq_sqrt (inv_pos.mpr hd).le,inv_mul_cancel_left₀ hd.ne']]
  obtain ⟨r,hr,z,hz,_,hn,he⟩ := h
  exact ⟨r,hr,z,hz,fun _ _ => ⟨subset_univ _,subset_univ _⟩,hn,he⟩

end Three.Sharp

/-- An open family of bad positive eight-tuples remains ambiguous under
every common positive scaling of the observation levels. -/
theorem three_site_bad_eight_scales :
    ∃ V : Set (Fin 8 → ℝ), IsOpen V ∧ V.Nonempty ∧
      ∀ t ∈ V, (∀ i, 0 < t i) ∧ StrictMono t ∧ ∀ d > (0:ℝ),
      ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
        ¬congruent μ ν ∧ ∀ i, mmse μ (d*t i) = mmse ν (d*t i) := by
  obtain ⟨x,h⟩ := Three.Sharp.Certificate.contact
  obtain ⟨A⟩ := Three.Design.chart (z₀:=Three.Design.base (Three.Sharp.trunk x))
    Three.Design.first_coeff h.positions.2.1
  obtain ⟨B⟩ := Three.Design.chart (z₀:=Three.Design.base (Three.Sharp.trunk x))
    Three.Design.second_coeff h.positions.2.2.1
  obtain ⟨a,b,ha,hab,hl,hr⟩ := h.crosses A B
  obtain ⟨t,ht⟩ := h.design ha hab hl hr (p:=fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp ht
  refine ⟨V,ho,⟨t,hv⟩,fun T hT => ?_⟩
  obtain ⟨hp,hi,hs⟩ := hV hT
  refine ⟨hp,hi,fun d hd => ?_⟩
  obtain ⟨μ,ν,hμ,hν,hf,hg,hn,hm,_,_,he⟩ := Three.Sharp.scales hs ha hd
  exact ⟨μ,ν,hμ,hν,hf,hg,hn,hm,he⟩

end MMSE
