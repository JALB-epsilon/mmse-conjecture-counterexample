import MFirstMismatch

/-! # The least spacing with different unordered endpoint data -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

def pairs (μ : Measure ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ e ∈ adjacent μ, extent e = d ∧
     ((mass μ e.1 = z.1 ∧ mass μ e.2 = z.2) ∨
      (mass μ e.1 = z.2 ∧ mass μ e.2 = z.1))}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma pairs_sub (h : μ.support = ↑A) (k : ν.support = ↑B) :
    pairs μ d ⊆ pairs ν d ↔ ¬ BadAt A (mass μ) B (mass ν) d := by
  rw [pairs,pairs,adjacent_links h,adjacent_links k]
  constructor
  · rintro hh ⟨e,he,rfl,hn⟩
    obtain ⟨f,hf,ht,hv⟩ := hh (show (mass μ e.1,mass μ e.2) ∈ _ from
      ⟨e,he,rfl,Or.inl ⟨rfl,rfl⟩⟩)
    exact hn ⟨f,hf,ht,hv⟩
  rintro hn z ⟨e,he,rfl,hz⟩
  have hu : matched (mass μ) B (mass ν) e := by_contra fun ht => hn ⟨e,he,rfl,ht⟩
  obtain ⟨f,hf,ht,hv⟩ := hu
  refine ⟨f,hf,ht,?_⟩
  rcases hz with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hv with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
    simp only [h3,h4,h1,h2] <;> tauto

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma mismatch_iff (h : μ.support = ↑A) (k : ν.support = ↑B) (d : ℝ) :
    pairs μ d ≠ pairs ν d ↔ Mismatch A (mass μ) B (mass ν) d := by
  rw [ne_eq,Set.Subset.antisymm_iff,pairs_sub h k,pairs_sub k h,Mismatch]
  tauto

lemma all_pieces (h : ∀ e ∈ links A, extent e < d) : pieces A d = spans A :=
  Finset.Subset.antisymm pieces_sub fun _ he => piece_iff.mpr ⟨he,fun _ hf _ _ => h _ hf⟩

lemma gap_bound (A B : Finset ℝ) :
    ∃ d, (∀ e ∈ links A, extent e < d) ∧ (∀ e ∈ links B, extent e < d) := by
  let D := insert 0 (((links A) ∪ (links B)).image extent)
  obtain ⟨x,_,hh⟩ := D.exists_max_image id ⟨0,Finset.mem_insert_self _ _⟩
  have hu (e) (he : e ∈ links A ∪ links B) : extent e < x+1 :=
    lt_of_le_of_lt (hh (extent e) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he)))
      (lt_add_one _)
  exact ⟨x+1,fun _ he => hu _ (Finset.mem_union_left _ he),
    fun _ he => hu _ (Finset.mem_union_right _ he)⟩

lemma no_mismatch (ha : Regular A w) (hb : Regular B v)
    (h : ¬∃ d, Mismatch A w B v d) : blockMM A w = blockMM B v := by
  obtain ⟨d,hd,hk⟩ := gap_bound A B
  have h1 : recognized A w B v d :=
    fun e he _ => by_contra fun hn => h ⟨extent e,Or.inl ⟨e,he,rfl,hn⟩⟩
  have h2 : recognized B v A w d :=
    fun e he _ => by_contra fun hn => h ⟨extent e,Or.inr ⟨e,he,rfl,hn⟩⟩
  ext s
  have hu := cancel_components ha hb h1 h2 s
  rw [all_pieces hd,all_pieces hk,sumAt,sumAt,←telescope ha.positive,←telescope hb.positive] at hu
  exact hu

lemma least_mismatch (hh : ∃ d, Mismatch A w B v d) :
    ∃ d, Mismatch A w B v d ∧ ∀ t, Mismatch A w B v t → d ≤ t := by
  classical
  let D := ((links A ∪ links B).image extent).filter (Mismatch A w B v)
  have inside (t) (ht : Mismatch A w B v t) : t ∈ D := by
    refine Finset.mem_filter.mpr ⟨?_,ht⟩
    rcases ht with ⟨e,he,rfl,_⟩|⟨e,he,rfl,_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ he)
    exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ he)
  obtain ⟨d,hd⟩ := hh
  obtain ⟨t,ht,hg⟩ := D.exists_min_image id ⟨d,inside d hd⟩
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun z hz => hg _ (inside z hz)⟩


lemma Generic.distance (ga : Generic μ) (gb : Generic ν) (hn : ¬congruent μ ν) :
    ∃ d, 0 < d ∧ IsLeast {a | pairs μ a ≠ pairs ν a} d ∧
      allExp (mmse μ) (mmse ν) (rate d) ∧
      (∀ᶠ s : ℝ in atTop, mmse μ s ≠ mmse ν s) ∧
      Tendsto (fun s : ℝ => -Real.log |mmse μ s-mmse ν s|/s) atTop (𝓝 (rate d)) := by
  have h := ga.finite.coe_toFinset.symm
  have k := gb.finite.coe_toFinset.symm
  have ha := ga.regular h
  have hb := gb.regular k
  have hu := funext (mmse_block (finite_second ga.finite) h ha.positive)
  have hv := funext (mmse_block (finite_second gb.finite) k hb.positive)
  have hh : ∃ d, Mismatch ga.finite.toFinset (mass μ) gb.finite.toFinset (mass ν) d := by
    apply by_contra
    intro he
    have hm := no_mismatch ha hb he
    exact hn (ga.exact gb (by rw [hu,hv,hm];exact (Eventually.of_forall fun _ => rfl).frequently))
  obtain ⟨d,hd,hg⟩ := least_mismatch hh
  refine ⟨d,mismatch_pos hd,⟨(mismatch_iff h k d).mpr hd,
    fun a ha' => hg _ ((mismatch_iff h k a).mp ha')⟩,?_⟩
  rw [hu,hv]
  exact first_limit hd hg ha hb

lemma edgeData_eq_iff (μ ν : Measure ℝ) (T : ℝ) :
    edgeData μ T = edgeData ν T ↔ ∀ d, rate d < T → pairs μ d = pairs ν d := by
  have hh (μ : Measure ℝ) (z : ℝ × ℝ × ℝ) :
      z ∈ edgeData μ T ↔ rate z.1 < T ∧ z.2 ∈ pairs μ z.1 := by
    constructor
    · rintro ⟨e,he,hf,hg,hp⟩
      exact ⟨by rwa [←hf],e,he,hf,hp⟩
    rintro ⟨ht,e,he,hl,hr⟩
    exact ⟨e,he,hl,by rwa [hl],hr⟩
  constructor
  · intro he d hd
    ext z
    have hu := Set.ext_iff.mp he (d,z)
    simpa only [hh,hd,true_and] using hu
  intro he
  ext z
  rw [hh,hh]
  by_cases hl : rate z.1 < T
  · rw [he z.1 hl]
  simp [hl]

end MMSE
