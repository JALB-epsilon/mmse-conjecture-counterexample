import MIncrement

/-! # Intervals in ordered finite configurations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C h q p : ℝ} {e f : ℝ × ℝ}

def spans (S : Finset ℝ) := (S ×ˢ S).filter (fun e => e.1 < e.2)
def middle (S : Finset ℝ) (e : ℝ × ℝ) := S.filter (fun x => e.1 < x ∧ x < e.2)
def extent (e : ℝ × ℝ) := e.2-e.1
def contribution (S : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) (e : ℝ × ℝ) :=
  increment (middle S e) w e.1 e.2 s

lemma span_iff : e ∈ spans S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 := by
  simp [spans,and_assoc]

lemma mid_iff : x ∈ middle S e ↔ x ∈ S ∧ e.1 < x ∧ x < e.2 := Finset.mem_filter

lemma span_inside (hw : ∀ x ∈ S, 0 < w x) (he : e ∈ spans S) :
    Inside (middle S e) w e.1 e.2 := by
  obtain ⟨hx,hy,h⟩ := span_iff.mp he
  exact ⟨hw _ hx,hw _ hy,fun x h => hw x (mid_iff.mp h).1,h,
    fun _ h => (mid_iff.mp h).2.1,fun _ h => (mid_iff.mp h).2.2⟩

lemma middle_congr (h : A ⊆ B)
    (hc : ∀ x ∈ B, e.1 < x → x < e.2 → x ∈ A) : middle A e = middle B e := by
  ext x
  rw [mid_iff,mid_iff]
  exact ⟨fun ⟨hx,hl,hr⟩ => ⟨h hx,hl,hr⟩,fun ⟨hx,hl,hr⟩ => ⟨hc x hx hl hr,hl,hr⟩⟩

structure Ends (S : Finset ℝ) (l r : ℝ) : Prop where
  left : l ∈ S
  right : r ∈ S
  ordered : l < r
  min : ∀ x ∈ S, l ≤ x
  max : ∀ x ∈ S, x ≤ r

namespace Ends
variable (H : Ends S l r)
include H
lemma span : (l,r) ∈ spans S := span_iff.mpr ⟨H.left,H.right,H.ordered⟩

lemma front_back : spans (S.erase l) ∪ spans (S.erase r) = (spans S).erase (l,r) := by
  ext ⟨x,y⟩
  simp only [Finset.mem_union,Finset.mem_erase,span_iff,ne_eq,Prod.mk.injEq]
  constructor
  · rintro (⟨⟨hxl,hx⟩,⟨_,hy⟩,h⟩|⟨⟨_,hx⟩,⟨hyr,hy⟩,h⟩)
    · exact ⟨fun e => hxl e.1,hx,hy,h⟩
    exact ⟨fun e => hyr e.2,hx,hy,h⟩
  rintro ⟨hne,hx,hy,h⟩
  by_cases hl : x = l
  · exact Or.inr ⟨⟨by linarith [H.ordered],hx⟩,⟨fun e => hne ⟨hl,e⟩,hy⟩,h⟩
  exact Or.inl ⟨⟨hl,hx⟩,⟨by linarith [H.min _ hx],hy⟩,h⟩

lemma both : spans (S.erase l) ∩ spans (S.erase r) = spans (middle S (l,r)) := by
  ext ⟨x,y⟩
  simp only [Finset.mem_inter,Finset.mem_erase,span_iff,mid_iff]
  constructor
  · rintro ⟨⟨⟨hl,hx⟩,⟨_,hy⟩,h⟩,⟨_,⟨hr,_⟩,_⟩⟩
    have h1 := lt_of_le_of_ne (H.min _ hx) (Ne.symm hl)
    have h2 := lt_of_le_of_ne (H.max _ hy) hr
    exact ⟨⟨hx,h1,h.trans h2⟩,⟨hy,h1.trans h,h2⟩,h⟩
  rintro ⟨⟨hx,h1,h2⟩,⟨hy,h3,h4⟩,h⟩
  exact ⟨⟨⟨h1.ne',hx⟩,⟨h3.ne',hy⟩,h⟩,⟨⟨h2.ne,hx⟩,⟨h4.ne,hy⟩,h⟩⟩

lemma mid_lt : middle S (l,r) ⊂ S := by
  refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
  exact (lt_irrefl l) (mid_iff.mp (h H.left)).2.1

lemma cut_l : insert r (middle S (l,r)) = S.erase l := by
  ext x
  simp only [Finset.mem_insert,mid_iff,Finset.mem_erase]
  constructor
  · rintro (rfl|⟨hx,h1,_⟩)
    · exact ⟨H.ordered.ne',H.right⟩
    exact ⟨h1.ne',hx⟩
  rintro ⟨h,hx⟩
  rcases (H.max _ hx).eq_or_lt with he|he
  · exact Or.inl he
  exact Or.inr ⟨hx,lt_of_le_of_ne (H.min _ hx) (Ne.symm h),he⟩

lemma cut_r : insert l (middle S (l,r)) = S.erase r := by
  ext x
  simp only [Finset.mem_insert,mid_iff,Finset.mem_erase]
  constructor
  · rintro (rfl|⟨hx,_,h1⟩)
    · exact ⟨H.ordered.ne,H.left⟩
    exact ⟨h1.ne,hx⟩
  rintro ⟨h,hx⟩
  rcases (H.min _ hx).eq_or_lt with he|he
  · exact Or.inl he.symm
  exact Or.inr ⟨hx,he,lt_of_le_of_ne (H.max _ hx) h⟩
end Ends


end MMSE
