import ADLocal

/-! # A pair of distinct laws for any seven prescribed samples -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

lemma extend {T : Set ℝ} (hT : T.Finite) (hc : T.ncard ≤ 7) (ht : ∀ s ∈ T, 0 < s) :
    ∃ t : Vec, (∀ i, 0 < t i) ∧ Function.Injective t ∧ T ⊆ range t := by
  obtain ⟨S,hsub,hs,hcard⟩ := (Ioi_infinite (0:ℝ)).exists_superset_ncard_eq
    (show T ⊆ Ioi 0 from fun s h => ht s h) hT hc
  have hf := finite_of_ncard_ne_zero (s:=S) (by omega)
  rw [ncard_eq_toFinset_card S hf] at hcard
  let e : Fin 7 ≃ ↥hf.toFinset :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hcard)).symm
  refine ⟨fun i => e i,fun i => hs (hf.mem_toFinset.mp (e i).property),
    (Subtype.val_injective.comp e.injective),fun s hs => ?_⟩
  let u : ↥hf.toFinset := ⟨s,hf.mem_toFinset.mpr (hsub hs)⟩
  exact ⟨e.symm u,congrArg Subtype.val (e.apply_symm_apply u)⟩

lemma design {T U : Set ℝ} (hT : T.Finite) (hc : T.ncard ≤ 7) (ht : ∀ s ∈ T, 0 < s)
    (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
      μ.support ⊆ U ∧ ν.support ⊆ U ∧ ¬congruent μ ν ∧
      ∀ s ∈ T, mmse μ s = mmse ν s := by
  obtain ⟨t,ht,hi,hsub⟩ := extend hT hc ht
  obtain ⟨x,h⟩ := contact
  obtain ⟨A⟩ := chart first_coeff h.b
  obtain ⟨B⟩ := chart second_coeff h.d
  obtain ⟨S⟩ := system A B ht hi
  obtain ⟨s,_,he⟩ := different A B h
  have ha := A.nearby hU (r:=fun v => v.1*v.2.1) (by fun_prop) (by simp)
  have hb := B.nearby hU continuous_fst rfl
  obtain ⟨a,hpos,z,hz,⟨hA,hB,hd⟩,hs⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioi 0).and
      (S.solve h (ha.and (hb.and he)))).exists
  obtain ⟨hf,hn⟩ := A.exact_card hz.1.1 (mul_pos (show 0 < a from hpos) hz.2)
  obtain ⟨hg,hm⟩ := B.exact_card hz.1.2 hpos
  refine ⟨A.priorAt (a*z.1) z,B.priorAt a z,A.probability hz.1.1 _,B.probability hz.1.2 _,
    hf,hg,hn,hm,hA,hB,different_scaled A B hpos hz hd,?_⟩
  intro s hs'
  obtain ⟨i,rfl⟩ := hsub hs'
  rw [← A.as_law hz.1.1,← B.as_law hz.1.2]
  exact hs i

lemma samples {k : ℕ} (hk : k ≤ 7) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i)
    {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
      μ.support ⊆ U ∧ ν.support ⊆ U ∧ ¬congruent μ ν ∧
      ∀ i, mmse μ (t i) = mmse ν (t i) := by
  have hc : (range t).ncard ≤ 7 := by
    rw [← image_univ]
    exact (ncard_image_le finite_univ).trans (by simpa [ncard_univ] using hk)
  obtain ⟨μ,ν,hμ,hν,hf,hg,hn,hm,ha,hb,he,h⟩ := design (finite_range t) hc
    (by rintro _ ⟨i,rfl⟩; exact ht i) hU
  exact ⟨μ,ν,hμ,hν,hf,hg,hn,hm,ha,hb,he,fun i => h _ (mem_range_self i)⟩

end Design

end Three

end MMSE
