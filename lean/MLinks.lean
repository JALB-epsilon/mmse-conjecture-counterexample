import MFiniteSpectrum

/-! # The binary contribution of consecutive support points -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

def links (S : Finset ℝ) := (spans S).filter (fun e => middle S e = ∅)
def atGap (S : Finset ℝ) (a : ℝ) := (links S).filter (fun e => extent e = a)
def tilt (w : ℝ → ℝ) (e : ℝ × ℝ) := Real.log (w e.1/w e.2)
def chord (w : ℝ → ℝ) (e : ℝ × ℝ) := extent e*√(w e.1*w e.2)
def label (w : ℝ → ℝ) (e : ℝ × ℝ) := (extent e,|tilt w e|)

lemma link_iff : e ∈ links S ↔ e ∈ spans S ∧ middle S e = ∅ := Finset.mem_filter

lemma gap_iff_link : e ∈ atGap S a ↔ e ∈ links S ∧ extent e = a := Finset.mem_filter

lemma link_order : e ∈ links S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 ∧
    ∀ x ∈ S, e.1 < x → x < e.2 → False := by
  rw [link_iff,span_iff]
  constructor
  · rintro ⟨⟨h1,h2,h3⟩,he⟩
    refine ⟨h1,h2,h3,fun z hz hl hr => ?_⟩
    have : z ∈ middle S e := mid_iff.mpr ⟨hz,hl,hr⟩
    simp [he] at this
  rintro ⟨h1,h2,h3,h⟩
  refine ⟨⟨h1,h2,h3⟩,Finset.eq_empty_of_forall_notMem fun t ht => ?_⟩
  obtain ⟨hx,hl,hr⟩ := mid_iff.mp ht
  exact h t hx hl hr

lemma link_span : links S ⊆ spans S := Finset.filter_subset _ _
lemma gap_link : atGap S a ⊆ links S := Finset.filter_subset _ _
lemma gap_span : atGap S a ⊆ spans S := gap_link.trans link_span
lemma extent_pos (he : e ∈ spans S) : 0 < extent e := sub_pos.mpr (span_iff.mp he).2.2

lemma chord_pos (hw : ∀ x ∈ S, 0 < w x) (he : e ∈ spans S) : 0 < chord w e :=
  mul_pos (extent_pos he) (Real.sqrt_pos.mpr
    (mul_pos (hw _ (span_iff.mp he).1) (hw _ (span_iff.mp he).2.1)))

lemma block_pair (hp : 0 < w x) (hq : 0 < w z) (hxz : x < z) (s y : ℝ) :
    blockRisk {x,z} w s y = jointLoss x z (w x*K s x y) (w z*K s z y) := by
  have h1 := mul_pos hp (K_pos s x y)
  have h2 := mul_pos hq (K_pos s z y)
  simpa [blockRisk,energy,atPoint,center,scores,bary,hxz.ne] using pair_tight h1 h2 x z

lemma pair_value (hp : 0 < w x) (hq : 0 < w z) (hxz : x < z) (hs : 0 < s) :
    blockMM {x,z} w s = (z-x)*√(w x*w z)*transform (z-x) (Real.log (w x/w z)) s := by
  rw [blockMM,←integral_add_right_eq_self _ (√s*((x+z)/2))]
  simp only [block_pair hp hq hxz,center_pair hp hq hs.le,
    profile_transform (sub_pos.mpr hxz) hs]

lemma link_value (hw : ∀ x ∈ S, 0 < w x) (he : e ∈ links S) (hs : 0 < s) :
    contribution S w s e = chord w e*transform (extent e) (tilt w e) s := by
  obtain ⟨he,hm⟩ := link_iff.mp he
  obtain ⟨hl,hr,ho⟩ := span_iff.mp he
  have hz : blockMM ∅ w s = 0 := by simp [blockMM,blockRisk]
  rw [contribution,increment,hm,hz,show insert e.1 (∅ : Finset ℝ) = {e.1} by rfl,
    show insert e.2 (∅ : Finset ℝ) = {e.2} by rfl,
    singleton_value (hw _ hl),singleton_value (hw _ hr),add_zero,add_zero,sub_zero]
  exact pair_value (hw _ hl) (hw _ hr) ho hs

lemma atGap_value (hw : ∀ x ∈ S, 0 < w x) (a : ℝ) (hs : 0 < s) :
    sumAt S w (atGap S a) s = superpose (atGap S a) a (tilt w) (chord w) s := by
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hl,ha⟩ := gap_iff_link.mp he
  rw [link_value hw hl hs,ha]


end MMSE
