import MExtend

/-! # Exact interval cancellation between recovered components -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

variable {g : ℝ × ℝ} {X Y Z : ℝ} {φ : ℝ → ℝ}

lemma increment_motion (h : Inside S w x y) (hc : c = 1 ∨ c = -1)
    (hl : v (motion b c x) = w x) (hr : v (motion b c y) = w y)
    (hw : ∀ t ∈ S, v (motion b c t) = w t) (s : ℝ) :
    increment S w x y s =
      increment (S.image (motion b c)) v (motion b c x) (motion b c y) s := by
  have hb : ∀ t ∈ insert y S, v (motion b c t) = w t := by simpa [hr] using hw
  have hf : ∀ t ∈ insert x S, v (motion b c t) = w t := by simpa [hl] using hw
  have h2 : ∀ t ∈ insert x (insert y S), v (motion b c t) = w t := by simpa [hl,hr] using hw
  have h1 := block_motion h.both hc h2 s
  have h3 := block_motion h.front hc hf s
  have h4 := block_motion h.back hc hb s
  simp only [Finset.image_insert] at h1 h3 h4
  rw [increment,increment,h1,h3,h4,block_motion h.hw hc hw]

lemma flip_increment (S : Finset ℝ) (v : ℝ → ℝ) (x y s : ℝ) :
    increment S v x y s = increment S v y x s := by
  rw [increment,increment,Finset.insert_comm,add_comm (blockMM (insert x S) v s)]

lemma recognized.transfer (h : recognized A w B v a) (ha : Regular A w) (hb : Regular B v)
    (s : ℝ) (e : ℝ × ℝ) (he : e ∈ pieces A a) :
    ∃ f ∈ pieces B a, face w v e f ∧ contribution A w s e = contribution B v s f := by
  obtain ⟨x,y⟩ := e
  obtain ⟨b,c,H⟩ := align_all ha.distinct hb.distinct h (piece_iff.mp he)
  have hu := increment_motion (span_inside ha.positive (pieces_sub he))
    H.sign H.left H.right H.weights s
  rw [H.image] at hu
  rcases H.comp with h1|h1
  · refine ⟨_,piece_iff.mpr h1,Or.inl ⟨H.left,H.right⟩,?_⟩
    rw [interior_up (span_iff.mp h1.1).2.2] at hu
    exact hu
  refine ⟨_,piece_iff.mpr h1,Or.inr ⟨H.right,H.left⟩,?_⟩
  rw [interior_flip,interior_up (span_iff.mp h1.1).2.2] at hu
  exact hu.trans (flip_increment _ _ _ _ _)

lemma face.flip (h : face w v e f) : face v w f e := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨h1.symm,h2.symm⟩
  exact Or.inr ⟨h2.symm,h1.symm⟩

lemma face.unique (h1 : face w v e g) (h2 : face w v f g) (ha : Set.InjOn w ↑A)
    (he : e ∈ spans A) (hf : f ∈ spans A) : e = f := by
  obtain ⟨he1,he2,ho⟩ := span_iff.mp he
  obtain ⟨hf1,hf2,hp⟩ := span_iff.mp hf
  rcases h1 with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rcases h2 with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Prod.ext (ha he1 hf1 (hl.symm.trans hu)) (ha he2 hf2 (hr.symm.trans hv))
  · exact False.elim (by linarith [ha he1 hf2 (hl.symm.trans hu),ha he2 hf1 (hr.symm.trans hv)])
  · exact False.elim (by linarith [ha he2 hf1 (hl.symm.trans hu),ha he1 hf2 (hr.symm.trans hv)])
  exact Prod.ext (ha he1 hf1 (hr.symm.trans hv)) (ha he2 hf2 (hl.symm.trans hu))

theorem cancel_components (ha : Regular A w) (hb : Regular B v) (h : recognized A w B v a)
    (k : recognized B v A w a) (s : ℝ) :
    sumAt A w (pieces A a) s = sumAt B v (pieces B a) s := by
  choose φ hφ heq ht using h.transfer ha hb s
  refine Finset.sum_bij φ hφ ?_ ?_ ht
  · intro e he f hf hgf
    have hv := heq _ he
    rw [hgf] at hv
    exact hv.unique (heq _ hf) ha.distinct (pieces_sub he) (pieces_sub hf)
  intro f hf
  obtain ⟨e,he,he',_⟩ := k.transfer hb ha s f hf
  exact ⟨e,he,(heq _ he).flip.unique he' hb.distinct (pieces_sub (hφ _ he)) (pieces_sub hf)⟩


end MMSE
