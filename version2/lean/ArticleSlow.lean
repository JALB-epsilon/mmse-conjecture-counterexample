import ZCompact

/-! # Lemma 10.3: a compactly supported law with infinitely many points in its support has the
larger error at every sufficiently high signal-to-noise ratio -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace MMSE.Article

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem finite_lt_compact (hμ : μ.support.Finite) (hk : IsCompact ν.support)
    (hν : ν.support.Infinite) : ∀ᶠ s : ℝ in atTop, mmse μ s < mmse ν s := by
  have hj : Integrable (fun x : ℝ => x^2) ν := by
    have hi : IntegrableOn (fun x : ℝ => x^2) ν.support ν :=
      (show Continuous (fun x : ℝ => x^2) by fun_prop).continuousOn.integrableOn_compact hk
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (s := ν.support)
      (Measure.support_mem_ae (μ := ν))] at hi
  obtain ⟨d, hd, H⟩ := finite_separated hμ.coe_toFinset.symm
  have hn : ¬ Spaced ν d := fun h => hν (h.compact_finite hd hk)
  unfold Spaced at hn
  push Not at hn
  obtain ⟨a, ha, b, hb, hab, hlt⟩ := hn
  filter_upwards [support_rate hj ha hb hab hlt (tailMass d), eventually_ge_atTop (1:ℝ)]
    with s h₁ h₂
  exact (H.upper (finite_second hμ) hd h₂).trans_lt h₁

/-- The same statement for the conditional mean-square errors. -/
theorem finite_lt_compact_channel {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {X Z : Ω → ℝ} {Y W : Ξ → ℝ} (A : Channel P X Z μ) (B : Channel Q Y W ν)
    (hμ : μ.support.Finite) (hk : IsCompact ν.support) (hν : ν.support.Infinite) :
    ∀ᶠ s : ℝ in atTop,
      (∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω => √s * X ω + Z ω) inferInstance] ω)^2 ∂P) <
      ∫ ω, (Y ω - Q[Y | MeasurableSpace.comap (fun ω => √s * Y ω + W ω) inferInstance] ω)^2 ∂Q := by
  filter_upwards [finite_lt_compact hμ hk hν] with s h
  exact ((A.formula s).2.trans_lt h).trans_eq (B.formula s).2.symm

#print axioms finite_lt_compact_channel
end MMSE.Article
