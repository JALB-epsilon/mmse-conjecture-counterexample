import ZRigidity

/-! # Two sampling regimes for a finite reference and a compact competitor -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}

lemma finite_invariant (hμ : μ.support.Finite) (hc : congruent μ ν) :
    mmse μ = mmse ν := by
  obtain ⟨b,c,hc,rfl⟩ := hc
  have hf : Measurable (motion b c) := by unfold motion; fun_prop
  change mmse μ = mmse (μ.map (motion b c))
  haveI := Measure.isProbabilityMeasure_map (μ:=μ) hf.aemeasurable
  have hi := motion_injective b hc
  have h := hμ.coe_toFinset.symm
  have k := mapped_finite h hf hi
  have hν : (μ.map (motion b c)).support.Finite := k ▸ (Finset.finite_toSet _)
  funext s
  rw [mmse_block (finite_second hμ) h (finite_mass h), mmse_block (finite_second hν) k (finite_mass k)]
  exact (block_motion (finite_mass h) hc (fun x _ => mapped_mass hf hi x) s).symm

omit [IsProbabilityMeasure ν] in
lemma Spaced.compact_finite (h : Spaced ν d) (hd : 0 < d) (hk : IsCompact ν.support) :
    ν.support.Finite := by
  obtain ⟨T,hT,ht,hc⟩ := hk.finite_cover_balls hd
  refine ht.subset fun y hy => ?_
  obtain ⟨x,hx,he⟩ := mem_iUnion₂.mp (hc hy)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at he
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · exact False.elim ((h x (hT hx) y hy hxy).not_gt he.2)
  · exact hx
  exact False.elim (by linarith [h y hy x (hT hx) hyx])

lemma finite_against_compact (hμ : μ.support.Finite) (hk : IsCompact ν.support)
    (h0 : ∃ᶠ s : ℝ in 𝓝[>] 0, mmse μ s = mmse ν s)
    (hhi : ∃ᶠ s : ℝ in atTop, mmse μ s = mmse ν s) : congruent μ ν := by
  have hj : Integrable (fun x : ℝ => x^2) ν := by
    have hi : IntegrableOn (fun x : ℝ => x^2) ν.support ν :=
      (show Continuous (fun x : ℝ => x^2) by fun_prop).continuousOn.integrableOn_compact hk
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (s:=ν.support) (Measure.support_mem_ae (μ:=ν))] at hi
  obtain ⟨d,hd,H⟩ := finite_separated hμ.coe_toFinset.symm
  have he : closeExp (mmse μ) (mmse ν) (rate d) :=
    ⟨0,le_rfl,hhi.mono fun s hs => by simp [hs]⟩
  have J := he.separated (finite_second hμ) hj H hd le_rfl
  exact Low.near_zero hμ (J.compact_finite hd hk) h0

end MMSE
