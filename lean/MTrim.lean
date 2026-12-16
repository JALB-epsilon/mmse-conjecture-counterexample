import MCancel

/-! # Isolating the first unresolved gap at exponential precision -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

variable {g : ℝ × ℝ} {X Y Z : ℝ} {φ : ℝ → ℝ}

def farFrom (A : Finset ℝ) (a : ℝ) := spans A \ (pieces A a ∪ atGap A a)

lemma remaining : farFrom A a ⊆ spans A := Finset.sdiff_subset

lemma atGap_off (h : e ∈ atGap A a) : e ∉ pieces A a := by
  intro he
  obtain ⟨hl,ht⟩ := gap_iff_link.mp h
  exact (piece_iff.mp he).2 _ hl le_rfl le_rfl |>.ne ht

lemma far_span (he : e ∈ farFrom A a) : a < extent e := by
  obtain ⟨hh,hk⟩ := Finset.mem_sdiff.mp he
  rw [Finset.mem_union,piece_iff,chain,gap_iff_link] at hk
  have ht : ¬ ∀ f ∈ links A, e.1 ≤ f.1 → f.2 ≤ e.2 → extent f < a :=
    fun h => hk (Or.inl ⟨hh,h⟩)
  push Not at ht
  obtain ⟨f,hf,hl,hr,hd⟩ := ht
  rcases (hd.trans (inner_le hl hr)).eq_or_lt with hv|hv
  · obtain rfl := inner_eq hl hr (hv.ge.trans hd)
    exact False.elim (hk (Or.inr ⟨hf,hv.symm⟩))
  exact hv

lemma trim_value (hw : ∀ x ∈ A, 0 < w x) (a s : ℝ) :
    sumAt A w (pieces A a) s + sumAt A w (atGap A a) s + sumAt A w (farFrom A a) s =
      blockMM A w s := by
  have hd : Disjoint (pieces A a) (atGap A a) :=
    Finset.disjoint_left.mpr fun _ h k => atGap_off k h
  rw [sumAt,sumAt,←Finset.sum_union hd]
  exact sumAt_split hw (Finset.union_subset pieces_sub gap_span) s

lemma rate_order (h : 0 < a) (hh : a < b) : rate a < rate b := by
  unfold rate; nlinarith

lemma buffer (ha : 0 < a) (ht : rate a < T) (A B : Finset ℝ) :
    ∃ t, rate a < t ∧ t ≤ T ∧ (∀ e ∈ farFrom A a, t ≤ rate (extent e)) ∧
      ∀ e ∈ farFrom B a, t ≤ rate (extent e) := by
  let D := insert T ((farFrom A a ∪ farFrom B a).image (fun e => rate (extent e)))
  have hs : T ∈ D := Finset.mem_insert_self _ _
  obtain ⟨t,h,hg⟩ := D.exists_min_image id ⟨T,hs⟩
  refine ⟨t,?_,hg _ hs,fun e he => hg _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_union_left _ he))),fun e he => hg _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_union_right _ he)))⟩
  rcases Finset.mem_insert.mp h with h|h
  · exact h ▸ ht
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
  exact rate_order ha ((Finset.mem_union.mp he).elim far_span far_span)

lemma closeExp.trim (h : closeExp (blockMM A w) (blockMM B v) T)
    (ha : Regular A w) (hb : Regular B v)
    (hu : recognized A w B v a) (hv : recognized B v A w a)
    (hp : 0 < a) (ht : rate a < T) :
    ∃ t, rate a < t ∧ closeExp (sumAt A w (atGap A a)) (sumAt B v (atGap B a)) t := by
  obtain ⟨t,hl,hm,hA,hB⟩ := buffer hp ht A B
  obtain ⟨C,hC,he⟩ := h
  have hu' := distance_nn w (farFrom A a)
  have hv' := distance_nn v (farFrom B a)
  refine ⟨t,hl,C+distanceBound w (farFrom A a)+distanceBound v (farFrom B a),by positivity,
    (he.and_eventually (eventually_ge_atTop 0)).mono ?_⟩
  rintro s ⟨he,hs⟩
  have h1 := sumAt_upper ha.positive remaining hA hs
  have h2 := sumAt_upper hb.positive remaining hB hs
  have h3 := sumAt_nn ha.positive (F:=farFrom A a) remaining s
  have h4 := sumAt_nn hb.positive (F:=farFrom B a) remaining s
  have ht' := he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hs))) hC)
  rw [←trim_value ha.positive a,←trim_value hb.positive a,cancel_components ha hb hu hv] at ht'
  obtain ⟨h5,h6⟩ := abs_le.mp ht'
  rw [abs_le,add_mul,add_mul]
  constructor <;> linarith


end MMSE
