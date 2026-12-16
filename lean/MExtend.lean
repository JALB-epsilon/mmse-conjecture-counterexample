import MChains

/-! # Extending a mass-preserving motion by one edge -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

variable {g : ℝ × ℝ} {X Y Z : ℝ} {φ : ℝ → ℝ}

structure Align (A : Finset ℝ) (w : ℝ → ℝ) (B : Finset ℝ) (v : ℝ → ℝ)
    (a x y b c : ℝ) : Prop where
  sign : c = 1 ∨ c = -1
  left : v (motion b c x) = w x
  right : v (motion b c y) = w y
  weights : ∀ t ∈ middle A (x,y), v (motion b c t) = w t
  comp : component B a (motion b c x) (motion b c y)
  image : (middle A (x,y)).image (motion b c) = interiorOf B (motion b c x) (motion b c y)

lemma aligned_link (h : (x,y) ∈ links A) (hl : y-x < a) (hm : matched w B v (x,y)) :
    ∃ b c, Align A w B v a x y b c := by
  obtain ⟨⟨u,t⟩,hf,hd,he⟩ := hm
  have hi := chain_of_link hf (hd.trans_lt hl)
  have hz := (link_iff.mp h).2
  change t-u = y-x at hd
  rcases he with ⟨hu,ht⟩|⟨hu,ht⟩
  · let b := u-x
    have h1 : motion b 1 x = u := by unfold motion b; ring
    have h2 : motion b 1 y = t := by unfold motion b; linarith
    refine ⟨b,1,Or.inl rfl,by rw [h1];exact hu,by rw [h2];exact ht,
      by simp [hz],?_,?_⟩
    · rw [h1,h2]; exact Or.inl hi
    rw [hz,h1,h2,Finset.image_empty,neighbors_empty (Or.inl hf)]
  let b := t+x
  have h1 : motion b (-1) x = t := by unfold motion b; ring
  have h2 : motion b (-1) y = u := by unfold motion b; linarith
  refine ⟨b,-1,Or.inr rfl,by rw [h1];exact ht,by rw [h2];exact hu,
    by simp [hz],?_,?_⟩
  · rw [h1,h2]; exact Or.inr hi
  rw [hz,h1,h2,Finset.image_empty,neighbors_empty (Or.inr hf)]

lemma further (hb : Set.InjOn v ↑B) (hm : matched w B v (y,z))
    (hY : Y ∈ B) (hy : v Y = w y) :
    ∃ Z, neighbors B Y Z ∧ v Z = w z ∧ |Z-Y| = z-y := by
  obtain ⟨⟨u,t⟩,hf,hd,he⟩ := hm
  obtain ⟨hu,ht,ho,_⟩ := link_order.mp hf
  change t-u = z-y at hd
  rcases he with ⟨hv,hw⟩|⟨hv,hw⟩
  · obtain rfl : Y = u := hb hY hu (hy.trans hv.symm)
    exact ⟨t,Or.inl hf,hw,(abs_of_pos (sub_pos.mpr ho)).trans hd⟩
  obtain rfl : Y = t := hb hY ht (hy.trans hw.symm)
  exact ⟨u,Or.inr hf,hv,(abs_sub_comm _ _).trans ((abs_of_pos (sub_pos.mpr ho)).trans hd)⟩

lemma orient (hc : c = 1 ∨ c = -1) (h : x < y) (he : |Z-motion b c y| = z-y)
    (ho : (motion b c x < motion b c y ∧ motion b c y < Z) ∨
      (Z < motion b c y ∧ motion b c y < motion b c x)) :
    Z = motion b c z := by
  rcases hc with rfl|rfl
  · have h1 : motion b 1 x < motion b 1 y := by simp [motion,h]
    rw [abs_of_pos (sub_pos.mpr (ho.resolve_right (fun h => h1.not_ge h.2.le)).2)] at he
    unfold motion at *
    linarith
  have h1 : motion b (-1) y < motion b (-1) x := by unfold motion;linarith
  rw [abs_of_neg (sub_neg.mpr (ho.resolve_left (fun h => h1.not_ge h.1.le)).1)] at he
  unfold motion at *
  linarith

lemma Align.extend (H : Align A w B v a x y b c) (ha : Set.InjOn w ↑A)
    (hb : Set.InjOn v ↑B) (hx : x ∈ A) (h : x < y) (hk : (y,z) ∈ links A)
    (hl : z-y < a) (hm : matched w B v (y,z)) : Align A w B v a x z b c := by
  obtain ⟨Z,hZ,hv,hd⟩ := further hb hm (component_right H.comp) H.right
  obtain ⟨_,hz,ho,_⟩ := link_order.mp hk
  have hn : motion b c x ≠ Z := fun he => (h.trans ho).ne
    (ha hx hz (H.left.symm.trans ((congrArg v he).trans hv)))
  have hu : Z ∉ interiorOf B (motion b c x) (motion b c y) := by
    rw [←H.image]
    intro he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hs,_,hh⟩ := mid_iff.mp ht
    exact (hh.trans ho).ne (ha hs hz ((H.weights t ht).symm.trans hv))
  have hr := neighbor_join H.comp hZ hn hu
  obtain rfl := orient H.sign h hd hr
  obtain ⟨hp,ht⟩ := neighbor_extend H.comp hZ (hd.trans_lt hl) hr
  refine ⟨H.sign,H.left,hv,?_,hp,?_⟩
  · rw [split_middle hk h]
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|he
    · exact H.right
    exact H.weights _ he
  rw [split_middle hk h,Finset.image_insert,H.image,ht]


def recognized (A : Finset ℝ) (w : ℝ → ℝ) (B : Finset ℝ) (v : ℝ → ℝ) (a : ℝ) :=
  ∀ e ∈ links A, extent e < a → matched w B v e

lemma align_all (ha : Set.InjOn w ↑A) (hb : Set.InjOn v ↑B) (hg : recognized A w B v a)
    (h : chain A a (x,z)) : ∃ b c, Align A w B v a x z b c := by
  suffices ∀ n : ℕ, ∀ t, (middle A (x,t)).card ≤ n → chain A a (x,t) →
      ∃ b c, Align A w B v a x t b c from this _ z le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t hn ht
    rcases (middle A (x,t)).eq_empty_or_nonempty with hz|hz
    · have hl := link_iff.mpr ⟨ht.1,hz⟩
      have hu := ht.2 _ hl le_rfl le_rfl
      exact aligned_link hl hu (hg _ hl hu)
    obtain ⟨y,hy,hk⟩ := last_link ht.1 hz
    obtain ⟨hs,h1,h2⟩ := mid_iff.mp hy
    have hx := (span_iff.mp ht.1).1
    have hh := chain_sub ht (f:=(x,y)) (span_iff.mpr ⟨hx,hs,h1⟩) le_rfl h2.le
    have hl := ht.2 _ hk h1.le le_rfl
    have hlt : (middle A (x,y)).card < n := by
      rw [split_middle hk h1,Finset.card_insert_of_notMem (by simp [mid_iff])] at hn
      exact hn
    obtain ⟨b,c,H⟩ := ih _ hlt y le_rfl hh
    exact ⟨b,c,H.extend ha hb hx h1 hk hl (hg _ hk hl)⟩

end MMSE
