import MIdentificationB

/-! # The edge data determined at every exponential accuracy -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}


def dataAt (A : Finset ℝ) (w : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ e ∈ links A, extent e = z.1 ∧ rate (extent e) < T ∧
    ((w e.1 = z.2.1 ∧ w e.2 = z.2.2) ∨ (w e.1 = z.2.2 ∧ w e.2 = z.2.1))}

lemma data_subset : dataAt A w T ⊆ dataAt B v T ↔
    (∀ e ∈ links A, rate (extent e) < T → matched w B v e) := by
  constructor
  · intro h e he ht
    obtain ⟨f,hf,hh,_,hw⟩ := h (show (extent e,w e.1,w e.2) ∈ dataAt A w T from
      ⟨e,he,rfl,ht,Or.inl ⟨rfl,rfl⟩⟩)
    exact ⟨f,hf,hh,hw⟩
  rintro h z ⟨e,he,hz,ht,hp⟩
  obtain ⟨f,hf,hh,hw⟩ := h e he ht
  refine ⟨f,hf,hh.trans hz,by rwa [hh],?_⟩
  rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hw with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
    simp only [h3,h4,h1,h2] <;> tauto

lemma limit_cut (ht : rate a = T)
    (h : dataAt A w T ⊆ dataAt B v T) : recognized A w B v a := by
  intro e he hv
  exact data_subset.mp h e he ((rate_order (extent_pos (link_span he)) hv).trans_eq ht)

lemma unresolved_span (he : e ∈ spans A \ pieces A a) : a ≤ extent e := by
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp he
  by_contra! hh
  exact h2 (piece_iff.mpr ⟨h1,fun f _ hl hr => (inner_le hl hr).trans_lt hh⟩)

def allExp (f g : ℝ → ℝ) (T : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, |f s-g s| ≤ C*Real.exp (-s*T)

lemma allExp.often {f g : ℝ → ℝ} (h : allExp f g T) : closeExp f g T := by
  obtain ⟨C,hC,he⟩ := h
  exact ⟨C,hC,((eventually_ge_atTop 0).mono he).frequently⟩

lemma sumAt_residual (hw : ∀ x ∈ A, 0 < w x)
    (ha : 0 < a) (ht : rate a = T) (hs : 0 ≤ s) :
    0 ≤ blockMM A w s - sumAt A w (pieces A a) s ∧
    blockMM A w s - sumAt A w (pieces A a) s ≤
      distanceBound w (spans A \ pieces A a)*Real.exp (-s*T) := by
  rw [←sumAt_split hw (pieces_sub (a:=a)) s,add_sub_cancel_left]
  refine ⟨sumAt_nn hw Finset.sdiff_subset _,sumAt_upper hw Finset.sdiff_subset ?_ hs⟩
  intro e he
  rcases (unresolved_span he).eq_or_lt with h|h
  · exact ht.ge.trans_eq (congrArg rate h)
  exact ht.ge.trans (rate_order ha h).le

lemma data_estimate (ha : Regular A w) (hb : Regular B v) (ht : 0 < T)
    (hh : dataAt A w T = dataAt B v T) : allExp (blockMM A w) (blockMM B v) T := by
  let a := √(8*T)
  have hp : 0 < a := by unfold a;positivity
  have he : rate a = T := by unfold rate a;rw [Real.sq_sqrt (by positivity)]; ring
  have h1 := limit_cut he hh.subset
  have h2 := limit_cut he hh.symm.subset
  have hl := distance_nn w (spans A \ pieces A a)
  have hr := distance_nn v (spans B \ pieces B a)
  refine ⟨_+_,add_nonneg hl hr,fun s hs => ?_⟩
  obtain ⟨h3,h4⟩ := sumAt_residual ha.positive hp he hs
  obtain ⟨h5,h6⟩ := sumAt_residual hb.positive hp he hs
  rw [cancel_components ha hb h1 h2] at h3 h4
  rw [abs_le,add_mul]
  constructor <;> linarith

theorem data_iff (ha : Regular A w) (hb : Regular B v) (ht : 0 < T) :
    (closeExp (blockMM A w) (blockMM B v) T ↔ dataAt A w T = dataAt B v T) ∧
    (allExp (blockMM A w) (blockMM B v) T ↔ dataAt A w T = dataAt B v T) := by
  have hd (h : closeExp (blockMM A w) (blockMM B v) T) : dataAt A w T = dataAt B v T :=
    Subset.antisymm (data_subset.mpr fun _ he hh => h.links_below ha hb he hh)
      (data_subset.mpr fun _ he hh => h.swap.links_below hb ha he hh)
  exact ⟨⟨hd,fun he => (data_estimate ha hb ht he).often⟩,
    ⟨fun h => hd h.often,data_estimate ha hb ht⟩⟩


def edgeData (μ : Measure ℝ) (T : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ e ∈ adjacent μ, extent e = z.1 ∧ rate (extent e) < T ∧
    ((mass μ e.1 = z.2.1 ∧ mass μ e.2 = z.2.2) ∨
     (mass μ e.1 = z.2.2 ∧ mass μ e.2 = z.2.1))}

omit [IsProbabilityMeasure μ] in
lemma finite_edgeData (h : μ.support = ↑A) (T : ℝ) :
    edgeData μ T = dataAt A (mass μ) T := by rw [edgeData,adjacent_links h];rfl

lemma Generic.invariants (ga : Generic μ) (gb : Generic ν) (ht : 0 < T) :
    (closeExp (mmse μ) (mmse ν) T ↔ edgeData μ T = edgeData ν T) ∧
    (allExp (mmse μ) (mmse ν) T ↔ edgeData μ T = edgeData ν T) := by
  have h1 := ga.finite.coe_toFinset.symm
  have h2 := gb.finite.coe_toFinset.symm
  have ha := ga.regular h1
  have hb := gb.regular h2
  rw [finite_edgeData h1,finite_edgeData h2,
    funext (mmse_block (finite_second ga.finite) h1 ha.positive),
    funext (mmse_block (finite_second gb.finite) h2 hb.positive)]
  exact data_iff ha hb ht

lemma below_iff {d : ℝ} (hd : 0 < d)
    (ha : Regular A w) (hb : Regular B v) :
    closeExp (blockMM A w) (blockMM B v) (rate d) ↔
    recognized A w B v d ∧ recognized B v A w d := by
  have ht : 0 < rate d := by unfold rate;positivity
  rw [(data_iff ha hb ht).1]
  refine ⟨fun hh => ⟨limit_cut rfl hh.subset,limit_cut rfl hh.symm.subset⟩,?_⟩
  rintro ⟨h1,h2⟩
  apply Subset.antisymm <;> rw [data_subset]
  · intro e he hh
    exact h1 _ he (by unfold rate at hh;nlinarith)
  intro e he hh
  exact h2 _ he (by unfold rate at hh;nlinarith)

end MMSE
