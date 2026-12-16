import MAggregate

/-! # Arbitrary unbounded sample sets for competitors with a gap above the spacing -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b d δ s t r x y z h T C : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Edge

def Isolated (ν : Measure ℝ) (d : ℝ) :=
  ∃ b : ℝ, d < b ∧ ∀ x ∈ ν.support, ∀ y ∈ ν.support, d < y-x → b ≤ y-x

omit [IsProbabilityMeasure ν] in
lemma finite_isolated (hf : ν.support.Finite) (d : ℝ) : Isolated ν d := by
  classical
  let S := hf.toFinset
  let F := (S ×ˢ S).filter (fun e => d < e.2-e.1)
  have hh (x) (hx : x ∈ ν.support) (y) (hy : y ∈ ν.support) (hd : d < y-x) :
      (x,y) ∈ F := by
    simp [F,S,hx,hy,hd]
  rcases F.eq_empty_or_nonempty with h|h
  · refine ⟨d+1,lt_add_one _,fun x hx y hy hv => ?_⟩
    have ht := hh x hx y hy hv
    rw [h] at ht
    simp at ht
  obtain ⟨e,he,hm⟩ := F.exists_min_image extent h
  exact ⟨extent e,(Finset.mem_filter.mp he).2,fun x hx y hy hv => hm (x,y) (hh x hx y hy hv)⟩

omit [IsProbabilityMeasure μ] in
lemma Reference.shorter (hμ : Reference μ a d) (hd : 0 < d) (hl : δ ≤ d) :
    SingleLength μ d δ := by
  have hc : ∃ r, common μ d r := by
    rcases hμ with h|⟨m,U⟩
    · let e := two_edge (show a < a+d by linarith) h
      simpa only [add_sub_cancel_left] using
        (show ∃ r, common μ (a+d-a) r from ⟨_,two_common e h rfl⟩)
    exact ⟨_,U.runs.labels⟩
  obtain ⟨r,hr⟩ := hc
  exact (narrow_of_common hr hl).1

omit [IsProbabilityMeasure ν] in
lemma Isolated.select (ho : Isolated ν d) (H : Spaced ν d) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ d < 2*δ ∧ SingleLength ν d δ := by
  obtain ⟨b,hb,hi⟩ := ho
  let δ := min d (b/2)
  have hu : d < 2*δ := by
    unfold δ
    rcases le_total d (b/2) with h|h
    · rw [min_eq_left h]; linarith
    rw [min_eq_right h]; linarith
  refine ⟨δ,by linarith,min_le_left _ _,hu,fun e => ?_⟩
  apply le_antisymm _ (H _ (left e) _ (right e) (ordered e))
  by_contra! hh
  have hle := hi _ (left e) _ (right e) hh
  have hv : δ ≤ b/2 := min_le_right _ _
  have ha := short e
  unfold gap at ha
  linarith

theorem isolated_extremal (hμ : Reference μ a d) (hd : 0 < d)
    (hj : Integrable (fun x : ℝ => x^2) ν) (ho : Isolated ν d)
    (he : closeExp (mmse μ) (mmse ν) T) (ht : rate d < T) :
    (∀ s ≥ 0, mmse μ s ≤ mmse ν s) ∧
    (∀ s ≥ 0, mmse ν s ≤ mmse μ s → congruent μ ν) := by
  have hi := hμ.finite
  have H := hμ.spaced hd
  have J := he.separated hi hj H hd ht.le
  obtain ⟨δ,hδ,hl,hu,hn⟩ := ho.select J hd
  have hm := hμ.shorter hd hl
  have A := H.weaken hl
  have B := J.weaken hl
  have hw := he.osc hi hj A B hδ hd hu hm hn ht
  have hx := labels_all hi hj A B hδ hm hn (Mixture.labels_eq hw)
  exact hx.precise.extremal one_pos hj hd hμ (rate_increasing hd hu)

lemma isolated_exact (hμ : Reference μ a d) (hd : 0 < d)
    (hj : Integrable (fun x : ℝ => x^2) ν) (ho : Isolated ν d)
    (he : ∃ᶠ s : ℝ in atTop, mmse μ s = mmse ν s) : congruent μ ν := by
  have ha : closeExp (mmse μ) (mmse ν) (rate d+1) :=
    ⟨0,le_rfl,he.mono fun s hs => by simp [hs]⟩
  obtain ⟨s,hs,hp⟩ := (he.and_eventually (eventually_ge_atTop 0)).exists
  exact (isolated_extremal hμ hd hj ho ha (lt_add_one _)).2 s hp hs.ge


end MMSE
