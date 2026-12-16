import MLinkMatch

/-! # Ordered components of previously recovered edges -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

variable {g : ℝ × ℝ} {X Y Z : ℝ} {φ : ℝ → ℝ}

def chain (S : Finset ℝ) (a : ℝ) (e : ℝ × ℝ) :=
  e ∈ spans S ∧ ∀ f ∈ links S, e.1 ≤ f.1 → f.2 ≤ e.2 → extent f < a

def pieces (S : Finset ℝ) (a : ℝ) :=
  (spans S).filter (fun e => ∀ f ∈ links S, e.1 ≤ f.1 → f.2 ≤ e.2 → extent f < a)

lemma piece_iff : e ∈ pieces S a ↔ chain S a e := Finset.mem_filter
lemma pieces_sub : pieces S a ⊆ spans S := Finset.filter_subset _ _

lemma inner_le (hl : e.1 ≤ f.1) (hr : f.2 ≤ e.2) : extent f ≤ extent e :=
  sub_le_sub hr hl

lemma inner_eq (hl : e.1 ≤ f.1) (hr : f.2 ≤ e.2) (h : extent e ≤ extent f) : e = f := by
  unfold extent at h
  exact Prod.ext (by linarith) (by linarith)

lemma chain_of_link (he : e ∈ links S) (ha : extent e < a) : chain S a e :=
  ⟨link_span he,fun _ _ hl hr => (inner_le hl hr).trans_lt ha⟩

lemma chain_join (hh : chain S a (x,y)) (hk : chain S a (y,z)) :
    chain S a (x,z) := by
  obtain ⟨hx,hy,h1⟩ := span_iff.mp hh.1
  obtain ⟨_,hz,h2⟩ := span_iff.mp hk.1
  refine ⟨span_iff.mpr ⟨hx,hz,h1.trans h2⟩,fun f hf hl hr => ?_⟩
  rcases le_or_gt f.2 y with h|h
  · exact hh.2 f hf hl h
  exact hk.2 f hf (le_of_not_gt fun ht => (link_order.mp hf).2.2.2 y hy ht h) hr

lemma chain_sub (h : chain S a e) (hf : f ∈ spans S)
    (hl : e.1 ≤ f.1) (hr : f.2 ≤ e.2) : chain S a f :=
  ⟨hf,fun _ hg hu hv => h.2 _ hg (hl.trans hu) (hv.trans hr)⟩

lemma last_link (he : (x,z) ∈ spans S) (hm : (middle S (x,z)).Nonempty) :
    ∃ y ∈ middle S (x,z), (y,z) ∈ links S := by
  obtain ⟨y,hy,hg⟩ := (middle S (x,z)).exists_max_image id hm
  obtain ⟨hs,h1,h2⟩ := mid_iff.mp hy
  refine ⟨y,hy,link_order.mpr ⟨hs,(span_iff.mp he).2.1,h2,fun t ht hlo hhi => ?_⟩⟩
  exact hlo.not_ge (hg t (mid_iff.mpr ⟨ht,h1.trans hlo,hhi⟩))

lemma split_middle (h : (y,z) ∈ links S) (hl : x < y) :
    middle S (x,z) = insert y (middle S (x,y)) := by
  obtain ⟨hy,hz,h1,hh⟩ := link_order.mp h
  ext t
  simp only [mid_iff,Finset.mem_insert]
  constructor
  · rintro ⟨ht,h2,h3⟩
    rcases lt_trichotomy t y with h|h|h
    · exact Or.inr ⟨ht,h2,h⟩
    · exact Or.inl h
    exact False.elim (hh _ ht h h3)
  rintro (rfl|⟨ht,h2,h3⟩)
  · exact ⟨hy,hl,h1⟩
  exact ⟨ht,h2,h3.trans h1⟩

def interiorOf (S : Finset ℝ) (x y : ℝ) := middle S (x,y) ∪ middle S (y,x)
def component (S : Finset ℝ) (a x y : ℝ) := chain S a (x,y) ∨ chain S a (y,x)
def neighbors (S : Finset ℝ) (x y : ℝ) := (x,y) ∈ links S ∨ (y,x) ∈ links S

lemma inside_iff : z ∈ interiorOf S x y ↔ z ∈ S ∧ (x < z ∧ z < y ∨ y < z ∧ z < x) := by
  simp [interiorOf,mid_iff,and_or_left]

lemma interior_flip (S : Finset ℝ) (x y : ℝ) : interiorOf S y x = interiorOf S x y :=
  Finset.union_comm _ _

lemma interior_up (hl : x < y) (S : Finset ℝ) : interiorOf S x y = middle S (x,y) := by
  ext z
  simp only [inside_iff,mid_iff]
  exact ⟨fun h => ⟨h.1,h.2.resolve_right (fun ⟨h1,h2⟩ => by linarith)⟩,
    fun h => ⟨h.1,Or.inl h.2⟩⟩

lemma component_left (h : component S a x y) : x ∈ S := by
  rcases h with h|h
  · exact (span_iff.mp h.1).1
  exact (span_iff.mp h.1).2.1

lemma component_right (h : component S a x y) : y ∈ S :=
  component_left (Or.symm h : component S a y x)

lemma component_ne (h : component S a x y) : x ≠ y := by
  rcases h with h|h
  · exact (span_iff.mp h.1).2.2.ne
  exact (span_iff.mp h.1).2.2.ne'

lemma neighbors_empty (h : neighbors S x y) : interiorOf S x y = ∅ := by
  rcases h with h|h
  · rw [interior_up (link_order.mp h).2.2.1]; exact (link_iff.mp h).2
  rw [interior_flip,interior_up (link_order.mp h).2.2.1]; exact (link_iff.mp h).2


lemma neighbor_join (h : component S a x y) (he : neighbors S y z) (hn : x ≠ z)
    (hz : z ∉ interiorOf S x y) :
    (x < y ∧ y < z) ∨ (z < y ∧ y < x) := by
  have hx := component_left h
  rcases h with hh|hh <;> rcases he with hk|hk
  · exact Or.inl ⟨(span_iff.mp hh.1).2.2,(link_order.mp hk).2.2.1⟩
  · have h1 : x < y := (span_iff.mp hh.1).2.2
    obtain ⟨h2,_,h3,h4⟩ := link_order.mp hk
    rcases hn.lt_or_gt with hv|hv
    · exact False.elim (hz (inside_iff.mpr ⟨h2,Or.inl ⟨hv,h3⟩⟩))
    exact False.elim (h4 x hx hv h1)
  · have h1 : y < x := (span_iff.mp hh.1).2.2
    obtain ⟨_,h2,h3,h4⟩ := link_order.mp hk
    rcases hn.lt_or_gt with hv|hv
    · exact False.elim (h4 x hx h1 hv)
    exact False.elim (hz (inside_iff.mpr ⟨h2,Or.inr ⟨h3,hv⟩⟩))
  exact Or.inr ⟨(link_order.mp hk).2.2.1,(span_iff.mp hh.1).2.2⟩

lemma join_up (h : component S a x y) (he : neighbors S y z) (ht : |z-y| < a)
    (h1 : x < y) (h2 : y < z) :
    component S a x z ∧ interiorOf S x z = insert y (interiorOf S x y) := by
  have hl : (y,z) ∈ links S :=
    he.resolve_right (fun h => h2.not_ge (link_order.mp h).2.2.1.le)
  have hc : chain S a (x,y) :=
    h.resolve_right (fun h => h1.not_ge (span_iff.mp h.1).2.2.le)
  rw [abs_of_pos (sub_pos.mpr h2)] at ht
  rw [interior_up (h1.trans h2),interior_up h1,split_middle hl h1]
  exact ⟨Or.inl (chain_join hc (chain_of_link hl ht)),rfl⟩

lemma neighbor_extend (h : component S a x y) (he : neighbors S y z) (ht : |z-y| < a)
    (ho : (x < y ∧ y < z) ∨ (z < y ∧ y < x)) :
    component S a x z ∧ interiorOf S x z = insert y (interiorOf S x y) := by
  rcases ho with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact join_up h he ht h1 h2
  have hl : (z,y) ∈ links S := he.resolve_left (fun h => h1.not_ge (link_order.mp h).2.2.1.le)
  have hc : chain S a (y,x) := h.resolve_left (fun h => h2.not_ge (span_iff.mp h.1).2.2.le)
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h1)] at ht
  refine ⟨Or.inr (chain_join (chain_of_link hl ht) hc),?_⟩
  obtain ⟨hz,hy,_,hh⟩ := link_order.mp hl
  rw [interior_flip S z x,interior_flip S y x,interior_up (h1.trans h2),interior_up h2]
  ext t
  simp only [mid_iff,Finset.mem_insert]
  constructor
  · rintro ⟨ht,h3,h4⟩
    rcases lt_trichotomy t y with hv|hv|hv
    · exact False.elim (hh t ht h3 hv)
    · exact Or.inl hv
    exact Or.inr ⟨ht,hv,h4⟩
  rintro (rfl|⟨ht,h3,h4⟩)
  · exact ⟨hy,h1,h2⟩
  exact ⟨ht,h1.trans h3,h4⟩

end MMSE
