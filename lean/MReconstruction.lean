import MTrim

/-! # Reconstruction from arbitrarily sparse high-SNR samples -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

variable {g : ℝ × ℝ} {X Y Z : ℝ} {φ : ℝ → ℝ}

open scoped Classical in
def unresolved (A : Finset ℝ) (w : ℝ → ℝ) (B : Finset ℝ) (v : ℝ → ℝ) (T : ℝ) :=
  (links A).filter fun e => rate (extent e) < T ∧ ¬matched w B v e

open scoped Classical in
lemma unresolved_iff : e ∈ unresolved A w B v T ↔
    e ∈ links A ∧ rate (extent e) < T ∧ ¬matched w B v e := Finset.mem_filter

lemma resolved_before (ht : rate a < T)
    (h : ∀ e ∈ unresolved A w B v T, a ≤ extent e) : recognized A w B v a := by
  intro e he hl
  by_contra hn
  exact hl.not_ge (h _ (unresolved_iff.mpr ⟨he,
    (rate_order (extent_pos (link_span he)) hl).trans ht,hn⟩))

lemma closeExp.next_link (h : closeExp (blockMM A w) (blockMM B v) T)
    (ha : Regular A w) (hb : Regular B v)
    (he : e ∈ unresolved A w B v T)
    (hA : ∀ f ∈ unresolved A w B v T, extent e ≤ extent f)
    (hB : ∀ f ∈ unresolved B v A w T, extent e ≤ extent f) : False := by
  obtain ⟨hl,ht,hn⟩ := unresolved_iff.mp he
  obtain ⟨t,hh,hm⟩ := h.trim ha hb (resolved_before ht hA) (resolved_before ht hB)
    (extent_pos (link_span hl)) ht
  exact hn (atGap_match ha hb hm hh (gap_iff_link.mpr ⟨hl,rfl⟩))

theorem closeExp.links_below (h : closeExp (blockMM A w) (blockMM B v) T)
    (ha : Regular A w) (hb : Regular B v) (he : e ∈ links A) (ht : rate (extent e) < T) :
    matched w B v e := by
  by_contra hh
  let D := unresolved A w B v T ∪ unresolved B v A w T
  have hm : e ∈ D := Finset.mem_union_left _ (unresolved_iff.mpr ⟨he,ht,hh⟩)
  obtain ⟨f,hf,hg⟩ := D.exists_min_image extent ⟨e,hm⟩
  have h1 (g) (hg' : g ∈ unresolved A w B v T) := hg g (Finset.mem_union_left _ hg')
  have h2 (g) (hg' : g ∈ unresolved B v A w T) := hg g (Finset.mem_union_right _ hg')
  rcases Finset.mem_union.mp hf with hu|hu
  · exact h.next_link ha hb hu h1 h2
  exact h.swap.next_link hb ha hu h2 h1

def Covered (S : Finset ℝ) (T : ℝ) := ∀ e ∈ links S, rate (extent e) < T

lemma ends_exist (ho : e ∈ spans A) : ∃ l r, Ends A l r := by
  obtain ⟨hx,hy,h⟩ := span_iff.mp ho
  obtain ⟨l,hl,h1⟩ := A.exists_min_image id ⟨_,hx⟩
  obtain ⟨r,hr,h2⟩ := A.exists_max_image id ⟨_,hy⟩
  exact ⟨l,r,hl,hr,lt_of_le_of_lt (h1 _ hx) (h.trans_le (h2 _ hy)),h1,h2⟩

theorem closeExp.motion_all (h : closeExp (blockMM A w) (blockMM B v) T)
    (ha : Regular A w) (hb : Regular B v) (ho : e ∈ spans A) (ht : Covered A T) :
    ∃ b c, (c = 1 ∨ c = -1) ∧ ∀ x ∈ A, v (motion b c x) = w x := by
  obtain ⟨l,r,H⟩ := ends_exist ho
  have hg : recognized A w B v (r-l+1) :=
    fun e he _ => h.links_below ha hb he (ht _ he)
  have hh : chain A (r-l+1) (l,r) := by
    refine ⟨H.span,fun f _ h1 h2 => ?_⟩
    exact (inner_le (e:=(l,r)) (f:=f) h1 h2).trans_lt (lt_add_one _)
  obtain ⟨b,c,hu⟩ := align_all ha.distinct hb.distinct hg hh
  refine ⟨b,c,hu.sign,fun x hx => ?_⟩
  rcases (H.min _ hx).eq_or_lt with h1|h1
  · rw [←h1]; exact hu.left
  rcases (H.max _ hx).eq_or_lt with h2|h2
  · rw [h2]; exact hu.right
  exact hu.weights _ (mid_iff.mpr ⟨hx,h1,h2⟩)


end MMSE
