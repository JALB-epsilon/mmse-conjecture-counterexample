import MEdgeData

/-! # Exact exponential rate of the difference between two distinct finite laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

def BadAt (A : Finset ℝ) (w : ℝ → ℝ) (B : Finset ℝ) (v : ℝ → ℝ) (d : ℝ) :=
  ∃ e ∈ links A, extent e = d ∧ ¬matched w B v e

def Mismatch (A : Finset ℝ) (w : ℝ → ℝ) (B : Finset ℝ) (v : ℝ → ℝ) (d : ℝ) :=
  BadAt A w B v d ∨ BadAt B v A w d

lemma bad_pos (h : BadAt A w B v d) : 0 < d := by
  obtain ⟨e,he,rfl,_⟩ := h
  exact extent_pos (link_span he)

lemma mismatch_pos (h : Mismatch A w B v d) : 0 < d := h.elim bad_pos bad_pos

lemma mismatch_cut (h : Mismatch A w B v d)
    (hm : ∀ z, Mismatch A w B v z → d ≤ z)
    (ha : Regular A w) (hb : Regular B v) (ht : 0 < T) :
    closeExp (blockMM A w) (blockMM B v) T ↔ T ≤ rate d := by
  constructor
  · intro he
    by_contra! hx
    rcases h with ⟨e,he',rfl,hg⟩|⟨e,he',rfl,hg⟩
    · exact hg (he.links_below ha hb he' hx)
    exact hg (he.swap.links_below hb ha he' hx)
  intro ht'
  rw [(data_iff ha hb ht).1]
  have hd := mismatch_pos h
  apply Subset.antisymm <;> rw [data_subset]
  · intro e he hx
    by_contra hn
    have hu := hm _ (Or.inl ⟨e,he,rfl,hn⟩)
    unfold rate at *
    nlinarith
  intro e he hx
  by_contra hn
  have hu := hm _ (Or.inr ⟨e,he,rfl,hn⟩)
  unfold rate at *
  nlinarith

lemma threshold_limit {f g : ℝ → ℝ} (ha : 0 < a)
    (he : ∀ T, 0 < T → (closeExp f g T ↔ T ≤ a))
    (h : allExp f g a) :
    (∀ᶠ s : ℝ in atTop, f s ≠ g s) ∧
    Tendsto (fun s : ℝ => -Real.log |f s-g s|/s) atTop (𝓝 a) := by
  have lower (b : ℝ) (hb : a < b) :
      ∀ᶠ s : ℝ in atTop, Real.exp (-s*b) < |f s-g s| := by
    by_contra hh
    have hh' := not_eventually.mp hh
    exact hb.not_ge ((he _ (ha.trans hb)).mp ⟨1,one_pos.le,hh'.mono
      fun s hs => by rw [one_mul]; exact not_lt.mp hs⟩)
  have hp : ∀ᶠ s : ℝ in atTop, 0 < |f s-g s| :=
    (lower _ (lt_add_one _)).mono fun _ hh => (Real.exp_pos _).trans hh
  refine ⟨hp.mono fun _ hs => sub_ne_zero.mp (abs_pos.mp hs),tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨C,_,hh⟩ := h
    filter_upwards [eventually_gt_atTop 0,hp,rate_compare one_pos hb C] with s hs hv ht
    have hu := (hh s hs.le).trans_lt ht
    rw [one_mul] at hu
    rw [lt_div_iff₀ hs]
    linarith [(Real.log_lt_iff_lt_exp hv).mpr hu]
  intro b hb
  filter_upwards [eventually_gt_atTop 0,hp,lower _ hb] with s hs hv ht
  rw [div_lt_iff₀ hs]
  linarith [(Real.lt_log_iff_exp_lt hv).mpr ht]

lemma first_limit (h : Mismatch A w B v d)
    (hm : ∀ z, Mismatch A w B v z → d ≤ z)
    (ha : Regular A w) (hb : Regular B v) :
    allExp (blockMM A w) (blockMM B v) (rate d) ∧
    (∀ᶠ s : ℝ in atTop, blockMM A w s ≠ blockMM B v s) ∧
    Tendsto (fun s : ℝ => -Real.log |blockMM A w s-blockMM B v s|/s) atTop (𝓝 (rate d)) := by
  have hd := mismatch_pos h
  have hp : 0 < rate d := by unfold rate; positivity
  have ht := mismatch_cut h hm ha hb hp
  have ht' := (data_iff ha hb hp).2.mpr ((data_iff ha hb hp).1.mp (ht.mpr le_rfl))
  exact ⟨ht',threshold_limit hp (fun _ hT => mismatch_cut h hm ha hb hT) ht'⟩


end MMSE
