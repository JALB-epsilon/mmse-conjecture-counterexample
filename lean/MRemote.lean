import MTelescope

/-! # A finite bound for any collection of remote intervals -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}

variable {F : Finset (ℝ × ℝ)}

def amplitude (w : ℝ → ℝ) (e : ℝ × ℝ) := (extent e)^2*√(w e.1*w e.2)
def sumAt (S : Finset ℝ) (w : ℝ → ℝ) (F : Finset (ℝ × ℝ)) (s : ℝ) :=
  ∑ e ∈ F, contribution S w s e
def distanceBound (w : ℝ → ℝ) (F : Finset (ℝ × ℝ)) := ∑ e ∈ F, amplitude w e

lemma distance_nn (w : ℝ → ℝ) (F : Finset (ℝ × ℝ)) : 0 ≤ distanceBound w F :=
  Finset.sum_nonneg (fun _ _ => by unfold amplitude;positivity)

lemma sumAt_nn (hw : ∀ x ∈ S, 0 < w x) (hF : F ⊆ spans S) (s : ℝ) :
    0 ≤ sumAt S w F s :=
  Finset.sum_nonneg (fun _ he => ((span_inside hw (hF he)).strict s).le)

lemma sumAt_pos (hw : ∀ x ∈ S, 0 < w x) (hF : F ⊆ spans S) (hp : F.Nonempty) (s : ℝ) :
    0 < sumAt S w F s :=
  Finset.sum_pos (fun _ he => (span_inside hw (hF he)).strict s) hp

lemma sumAt_upper (hw : ∀ x ∈ S, 0 < w x) (hF : F ⊆ spans S)
    (hT : ∀ e ∈ F, T ≤ rate (extent e)) (hs : 0 ≤ s) :
    sumAt S w F s ≤ distanceBound w F*Real.exp (-s*T) := by
  rw [sumAt,distanceBound,Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ((span_inside hw (hF he)).upper hs).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hT e he) (neg_nonpos.mpr hs)))
    (by unfold amplitude; positivity : 0 ≤ amplitude w e)

lemma sumAt_split (hw : ∀ x ∈ S, 0 < w x) (hF : F ⊆ spans S) (s : ℝ) :
    sumAt S w F s + sumAt S w (spans S \ F) s = blockMM S w s := by
  rw [add_comm,sumAt,sumAt,Finset.sum_sdiff hF,←telescope hw]

def Before (A B : Finset ℝ) (d : ℝ) := ∀ x ∈ A, ∀ y ∈ B, d ≤ y-x

namespace Before
variable (h : Before A B d) (hd : 0 < d)
include h hd
lemma ordered (hx : x ∈ A) (hy : y ∈ B) : x < y :=
  sub_pos.mp (hd.trans_le (h x hx y hy))

lemma disjoint : Disjoint A B :=
  Finset.disjoint_left.mpr fun _ hx hy => (h.ordered hd hx hy).false

lemma left : Consecutive A (A ∪ B) := by
  refine ⟨Finset.subset_union_left,fun _ _ b hb x hx _ hxb => ?_⟩
  rcases Finset.mem_union.mp hx with ht|ht
  · exact ht
  exact False.elim ((h.ordered hd hb ht).not_ge hxb.le)

lemma right : Consecutive B (A ∪ B) := by
  refine ⟨Finset.subset_union_right,fun a ha _ _ x hx hax _ => ?_⟩
  rcases Finset.mem_union.mp hx with ht|ht
  · exact False.elim ((h.ordered hd ht ha).not_ge hax.le)
  exact ht

lemma no_overlap : Disjoint (spans A) (spans B) := by
  apply Finset.disjoint_left.mpr
  intro e ha hb
  exact Finset.disjoint_left.mp (h.disjoint hd) (span_iff.mp ha).1 (span_iff.mp hb).1

def cross (A B : Finset ℝ) := spans (A ∪ B) \ (spans A ∪ spans B)

lemma crossing (he : e ∈ cross A B) : e.1 ∈ A ∧ e.2 ∈ B := by
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hl,hr,ho⟩ := span_iff.mp he
  rcases Finset.mem_union.mp hl with hl|hl <;> rcases Finset.mem_union.mp hr with hr|hr
  · exact False.elim (hn (Finset.mem_union_left _ (span_iff.mpr ⟨hl,hr,ho⟩)))
  · exact ⟨hl,hr⟩
  · exact False.elim ((h.ordered hd hr hl).not_ge ho.le)
  exact False.elim (hn (Finset.mem_union_right _ (span_iff.mpr ⟨hl,hr,ho⟩)))

lemma exists_cross (ha : A.Nonempty) (hb : B.Nonempty) : (cross A B).Nonempty := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨(x,y),Finset.mem_sdiff.mpr ⟨span_iff.mpr
    ⟨Finset.mem_union_left _ hx,Finset.mem_union_right _ hy,h.ordered hd hx hy⟩,?_⟩⟩
  intro hh
  rcases Finset.mem_union.mp hh with hh|hh
  · exact Finset.disjoint_left.mp (h.disjoint hd) (span_iff.mp hh).2.1 hy
  exact Finset.disjoint_left.mp (h.disjoint hd) hx (span_iff.mp hh).1

end Before


end MMSE
