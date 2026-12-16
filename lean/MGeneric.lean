import MReconstruction

/-! # Finite measures, adjacency labels and transport -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

def adjacent (μ : Measure ℝ) : Set (ℝ × ℝ) :=
  {e | e.1 ∈ μ.support ∧ e.2 ∈ μ.support ∧ e.1 < e.2 ∧
     ∀ x ∈ μ.support, e.1 < x → x < e.2 → False}

structure Generic (μ : Measure ℝ) : Prop where
  finite : μ.support.Finite
  atoms : Set.InjOn (mass μ) μ.support
  labels : Set.InjOn (label (mass μ)) (adjacent μ)

omit [IsProbabilityMeasure μ] in
lemma adjacent_links (h : μ.support = ↑A) : adjacent μ = ↑(links A) := by
  ext e
  rw [Finset.mem_coe,link_order,adjacent,h]
  rfl

lemma Generic.regular (g : Generic μ) (h : μ.support = ↑A) : Regular A (mass μ) := by
  refine ⟨finite_mass h,?_,?_⟩
  · rw [←h];exact g.atoms
  rw [←adjacent_links h]
  exact g.labels

omit [IsProbabilityMeasure μ] in
lemma finite_separated (h : μ.support = ↑A) : ∃ d > 0, Spaced μ d := by
  rcases (spans A).eq_empty_or_nonempty with h'|h'
  · refine ⟨1,one_pos,fun a ha b hb hlt => ?_⟩
    rw [h] at ha hb
    have hv : (a,b) ∈ spans A := span_iff.mpr ⟨ha,hb,hlt⟩
    simp [h'] at hv
  obtain ⟨e,he,hx⟩ := (spans A).exists_min_image extent h'
  refine ⟨extent e,extent_pos he,fun a ha b hb hlt => ?_⟩
  rw [h] at ha hb
  exact hx (a,b) (span_iff.mpr ⟨ha,hb,hlt⟩)

lemma finite_transport (h : μ.support = ↑A) (k : ν.support = ↑B)
    (hc : c = 1 ∨ c = -1) (hv : ∀ x ∈ A, mass ν (motion b c x) = mass μ x) :
    congruent μ ν := by
  obtain ⟨d,hd,H⟩ := finite_separated h
  obtain ⟨t,ht,J⟩ := finite_separated k
  have h1 : Spaced μ (min d t) :=
    fun _ hx _ hy ho => (min_le_left _ _).trans (H _ hx _ hy ho)
  have h2 : Spaced ν (min d t) :=
    fun _ hx _ hy ho => (min_le_right _ _).trans (J _ hx _ hy ho)
  refine ⟨b,c,hc,transport (lt_min hd ht) h1 h2 (f:=motion b c) (by unfold motion;fun_prop)
    (motion_injective _ hc) ?_⟩
  rw [h]
  exact fun x hx => (hv _ hx).symm

lemma Generic.identify (ga : Generic μ) (gb : Generic ν) (hx : x ∈ μ.support)
    (hz : z ∈ μ.support) (h : x < z) (ht : ∀ e ∈ adjacent μ, rate (extent e) < T)
    (he : closeExp (mmse μ) (mmse ν) T) : congruent μ ν := by
  have h1 := ga.finite.coe_toFinset.symm
  have h2 := gb.finite.coe_toFinset.symm
  have ha := ga.regular h1
  have hb := gb.regular h2
  have hm : mmse μ = blockMM _ _ := funext (mmse_block (finite_second ga.finite) h1 ha.positive)
  have hn : mmse ν = blockMM _ _ := funext (mmse_block (finite_second gb.finite) h2 hb.positive)
  rw [hm,hn] at he
  rw [adjacent_links h1] at ht
  rw [h1] at hx hz
  obtain ⟨b,c,hc,hv⟩ := he.motion_all ha hb
    ((span_iff (e:=(x,z))).mpr ⟨hx,hz,h⟩) ht
  exact finite_transport h1 h2 hc hv

omit [IsProbabilityMeasure μ] in
lemma Generic.ceiling (ha : Generic μ) : ∃ T, ∀ e ∈ adjacent μ, rate (extent e) < T := by
  let A := links ha.finite.toFinset
  rw [adjacent_links ha.finite.coe_toFinset.symm]
  rcases A.eq_empty_or_nonempty with he|he
  · exact ⟨1,by change ∀ e ∈ (↑A : Set (ℝ × ℝ)), _;simp [he]⟩
  obtain ⟨e,_,hh⟩ := A.exists_max_image (fun e => rate (extent e)) he
  exact ⟨rate (extent e)+1,fun f hf => (hh f hf).trans_lt (lt_add_one _)⟩


lemma singleton_support (hs : ¬ ∃ x ∈ μ.support, ∃ z ∈ μ.support, x < z) :
    ∃ a : ℝ, μ.support = ↑({a} : Finset ℝ) := by
  obtain ⟨x,hx⟩ := Measure.nonempty_support (NeZero.ne μ)
  refine ⟨x,?_⟩
  ext z
  rw [Finset.mem_coe,Finset.mem_singleton]
  refine ⟨fun hz => ?_,by rintro rfl;exact hx⟩
  exact le_antisymm (le_of_not_gt fun h => hs ⟨x,hx,z,hz,h⟩)
    (le_of_not_gt fun h => hs ⟨z,hz,x,hx,h⟩)

lemma Generic.exact (ga : Generic μ) (gb : Generic ν)
    (he : ∃ᶠ s : ℝ in atTop, mmse μ s = mmse ν s) : congruent μ ν := by
  by_cases hx : ∃ x ∈ μ.support, ∃ z ∈ μ.support, x < z
  · obtain ⟨x,hx,z,hz,h⟩ := hx
    obtain ⟨T,ht⟩ := ga.ceiling
    exact ga.identify gb hx hz h ht ⟨0,le_rfl,he.mono fun s hs => by simp [hs]⟩
  obtain ⟨a,h1⟩ := singleton_support hx
  have hy : ¬ ∃ x ∈ ν.support, ∃ z ∈ ν.support, x < z := by
    rintro ⟨x,hx,z,hz,h⟩
    obtain ⟨s,hs⟩ := he.exists
    rw [mmse_block (finite_second ga.finite) h1 (finite_mass h1),
      singleton_value (finite_mass h1 a (Finset.mem_singleton_self a))] at hs
    exact (pos_input (finite_second gb.finite) hx hz h.ne s).ne hs
  obtain ⟨b,h2⟩ := singleton_support hy
  have ha : mass μ a = 1 := by simpa using full_mass h1
  have hb : mass ν b = 1 := by simpa using full_mass h2
  apply finite_transport h1 h2 (b:=b-a) (Or.inl rfl)
  simp [motion,ha,hb]

end MMSE
