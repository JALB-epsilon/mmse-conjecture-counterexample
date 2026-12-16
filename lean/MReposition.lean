import MWiden

/-! # Mass preservation and the precision boundary for a displaced block -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

variable {g : ℝ × ℝ} {X Y Z : ℝ} {φ : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
lemma mapped_mass (hf : Measurable φ) (hi : Function.Injective φ) (x : ℝ) :
    mass (μ.map φ) (φ x) = mass μ x := by
  rw [mass,mass,measureReal_def,measureReal_def,Measure.map_apply hf (measurableSet_singleton _)]
  simp [Set.preimage,hi.eq_iff]

lemma mapped_finite (h : μ.support = ↑A) (hf : Measurable φ) (hi : Function.Injective φ) :
    (μ.map φ).support = ↑(A.image φ) := by
  haveI := Measure.isProbabilityMeasure_map (μ:=μ) hf.aemeasurable
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed (A.image φ).finite_toSet.isClosed
    change μ.map φ (↑(A.image φ) : Set ℝ)ᶜ = 0
    rw [Measure.map_apply hf (A.image φ).finite_toSet.measurableSet.compl]
    apply measure_mono_null _ Measure.measure_compl_support
    intro x hx
    rw [h]
    exact fun hv => hx (Finset.mem_image_of_mem _ hv)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  by_contra hh
  exact (finite_mass h x hx).ne' ((mapped_mass hf hi x).symm.trans (mass_off hh))

lemma move_regular (ho : StrictMono φ) (hv : ∀ x, v (φ x) = w x)
    (ha : Regular A w)
    (hg : ∀ f ∈ links A, ∀ g ∈ links A, extent (moved φ f) = extent (moved φ g) →
      extent f = extent g) :
    Regular (A.image φ) v := by
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [hv]
    exact ha.positive _ hz
  · intro x hx y hy he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    rw [hv,hv] at he
    exact congrArg _ (ha.distinct hz hu he)
  rw [moved_links ho]
  intro f hf g hg' he
  obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨e',hh,rfl⟩ := Finset.mem_image.mp hg'
  have hx := hg e he' e' hh (congrArg Prod.fst he)
  have hy : |tilt w e| = |tilt w e'| := by
    simpa only [label,tilt,moved,hv] using congrArg Prod.snd he
  exact congrArg _ (ha.labels he' hh (Prod.ext hx hy))

lemma Longest.uncut (h : Longest A e) (ht : 0 < t)
    (hw : ∀ x, v (widen e.1 t x) = w x) :
    recognized A w (A.image (widen e.1 t)) v (extent e) ∧
    recognized (A.image (widen e.1 t)) v A w (extent e) := by
  have ho := widen_order e.1 ht
  constructor
  · intro f hf hn
    have hh : f ≠ e := fun he => hn.ne (congrArg extent he)
    exact ⟨_,(moved_link ho).mpr hf,widen_same h.edge hf hh t,Or.inl ⟨hw _,hw _⟩⟩
  intro f hf hn
  rw [moved_links ho] at hf
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  have hh : g ≠ e := by
    rintro rfl
    rw [widen_more h.edge] at hn
    linarith
  exact ⟨g,hg,(widen_same h.edge hg hh t).symm,Or.inl ⟨(hw _).symm,(hw _).symm⟩⟩

lemma Longest.changed (h : Longest A e) (ht : 0 < t) (w v : ℝ → ℝ) :
    Mismatch A w (A.image (widen e.1 t)) v (extent e+t) := by
  have ho := widen_order e.1 ht
  refine Or.inr ⟨_,(moved_link ho).mpr h.edge,widen_more h.edge t,?_⟩
  rintro ⟨f,hf,hx,_⟩
  rw [widen_more h.edge] at hx
  linarith [h.longest f hf]


lemma not_rigid (h : μ.support = ↑A) (hf : Measurable (widen e.1 t))
    (he : e ∈ links A) (ht : 0 < t) : ¬congruent μ (μ.map (widen e.1 t)) := by
  rintro ⟨b,c,hc,hh⟩
  change μ.map (widen e.1 t) = μ.map (motion b c) at hh
  have hs := mapped_finite h hf (widen_order e.1 ht).injective
  rw [hh,mapped_finite h (by unfold motion; fun_prop) (motion_injective _ hc)] at hs
  have hem : A.image (motion b c) = A.image (widen e.1 t) := Finset.coe_injective hs
  obtain ⟨l,r,H⟩ := ends_exist (link_span he)
  have h1 := H.min _ (link_order.mp he).1
  have h2 := (link_order.mp he).2.2.1.trans_le (H.max _ (link_order.mp he).2.1)
  obtain ⟨x,hx,h3⟩ := Finset.mem_image.mp
    (show widen e.1 t l ∈ A.image (motion b c) by rw [hem];exact Finset.mem_image_of_mem _ H.left)
  obtain ⟨y,hy,h4⟩ := Finset.mem_image.mp
    (show widen e.1 t r ∈ A.image (motion b c) by rw [hem];exact Finset.mem_image_of_mem _ H.right)
  rw [widen,if_pos h1,motion] at h3
  rw [widen,if_neg h2.not_ge,motion] at h4
  rcases hc with rfl|rfl <;> linarith [H.min _ hx,H.min _ hy,H.max _ hx,H.max _ hy]

omit [IsProbabilityMeasure μ] in
lemma regular_measure (h : μ.support = ↑A) (hr : Regular A (mass μ)) : Generic μ := by
  refine ⟨by rw [h];exact Finset.finite_toSet _,?_,?_⟩
  · rw [h];exact hr.distinct
  rw [adjacent_links h]
  exact hr.labels

theorem Generic.at_boundary (g : Generic μ) (he : e ∈ adjacent μ) (ht : 0 < t)
    (hl : ∀ f ∈ adjacent μ, extent f ≤ extent e) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Generic ν ∧
      ν = μ.map (widen e.1 t) ∧ ¬congruent μ ν ∧
      allExp (mmse μ) (mmse ν) (rate (extent e)) := by
  have h := g.finite.coe_toFinset.symm
  have ha := g.regular h
  rw [adjacent_links h] at he hl
  have hg : Longest g.finite.toFinset e := ⟨he,hl⟩
  have ho := widen_order e.1 ht
  have hf : Measurable (widen e.1 t) := measurable_id.ite measurableSet_Iic
    (measurable_id.add_const t)
  haveI := Measure.isProbabilityMeasure_map (μ:=μ) hf.aemeasurable
  have h' := mapped_finite h hf ho.injective
  have hv := mapped_mass (μ:=μ) hf ho.injective
  have hb := move_regular ho hv ha fun _ hf _ hk => hg.preserve ht hf hk
  have gb := regular_measure h' hb
  refine ⟨_,inferInstance,gb,rfl,not_rigid h hf he ht,?_⟩
  rw [funext (mmse_block (finite_second g.finite) h ha.positive),
    funext (mmse_block (finite_second gb.finite) h' hb.positive)]
  have hd := extent_pos (link_span hg.edge)
  have hs := (below_iff hd ha hb).mpr (hg.uncut ht hv)
  have hp : 0 < rate (extent e) := by unfold rate; positivity
  exact (data_iff ha hb hp).2.mpr ((data_iff ha hb hp).1.mp hs)

end MMSE
