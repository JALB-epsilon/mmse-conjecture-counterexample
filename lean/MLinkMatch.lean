import MLinks

/-! # Individual edge recovery from distinct labels -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

structure Regular (S : Finset ℝ) (w : ℝ → ℝ) : Prop where
  positive : ∀ x ∈ S, 0 < w x
  distinct : Set.InjOn w ↑S
  labels : Set.InjOn (label w) ↑(links S)

def face (w v : ℝ → ℝ) (e f : ℝ × ℝ) :=
  (v f.1 = w e.1 ∧ v f.2 = w e.2) ∨ (v f.1 = w e.2 ∧ v f.2 = w e.1)

def matched (w : ℝ → ℝ) (B : Finset ℝ) (v : ℝ → ℝ) (e : ℝ × ℝ) :=
  ∃ f ∈ links B, extent f = extent e ∧ face w v e f

lemma Regular.ratio (h : Regular A w) (a : ℝ) : Set.InjOn (fun e => |tilt w e|) ↑(atGap A a) := by
  intro e he f hf hv
  obtain ⟨hl,ht⟩ := gap_iff_link.mp he
  obtain ⟨hr,ht'⟩ := gap_iff_link.mp hf
  exact h.labels hl hr (Prod.ext (ht.trans ht'.symm) hv)

lemma endpoints (hw : ∀ x ∈ A, 0 < w x) (hv : ∀ x ∈ B, 0 < v x)
    (he : e ∈ spans A) (hf : f ∈ spans B) (hd : extent f = extent e)
    (hl : |tilt v f| = |tilt w e|) (hc : chord v f = chord w e) : face w v e f := by
  rw [chord,chord,hd] at hc
  have hh := mul_left_cancel₀ (extent_pos he).ne' hc
  obtain ⟨h1,h2⟩ := recover_mass (hw _ (span_iff.mp he).1) (hw _ (span_iff.mp he).2.1)
  obtain ⟨h3,h4⟩ := recover_mass (hv _ (span_iff.mp hf).1) (hv _ (span_iff.mp hf).2.1)
  unfold tilt at hl
  rw [hh] at h3 h4
  rcases abs_eq_abs.mp hl with h|h
  · rw [h] at h3 h4
    exact Or.inl ⟨h3.trans h1.symm,h4.trans h2.symm⟩
  rw [h,neg_div] at h3 h4
  rw [neg_neg] at h4
  exact Or.inr ⟨h3.trans h2.symm,h4.trans h1.symm⟩

lemma atGap_match (ha : Regular A w) (hb : Regular B v)
    (h : closeExp (sumAt A w (atGap A a)) (sumAt B v (atGap B a)) T)
    (ht : rate a < T) (he : e ∈ atGap A a) : matched w B v e := by
  obtain ⟨C,hC,heq⟩ := h
  have hu : closeExp (superpose (atGap A a) a (tilt w) (chord w))
      (superpose (atGap B a) a (tilt v) (chord v)) T := by
    refine ⟨C,hC,(heq.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
    rintro s ⟨h,hs⟩
    rwa [←atGap_value ha.positive a hs,←atGap_value hb.positive a hs]
  have ha' := (extent_pos (gap_span he)).trans_eq (gap_iff_link.mp he).2
  obtain ⟨f,hf,hr,hw⟩ := hu.distinct ht ha' (ha.ratio a) (hb.ratio a) he
    (chord_pos ha.positive (gap_span he))
  have hd := (gap_iff_link.mp hf).2.trans (gap_iff_link.mp he).2.symm
  exact ⟨f,gap_link hf,hd,endpoints ha.positive hb.positive (gap_span he)
    (gap_span hf) hd hr hw⟩


end MMSE
