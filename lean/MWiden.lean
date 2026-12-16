import MResolution

/-! # Separating a longest gap while preserving all shorter labeled neighbors -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

variable {g : ℝ × ℝ} {X Y Z : ℝ} {φ : ℝ → ℝ}

def widen (l t x : ℝ) := if x ≤ l then x else x+t
def moved (φ : ℝ → ℝ) (e : ℝ × ℝ) := (φ e.1,φ e.2)

lemma widen_order (l : ℝ) (ht : 0 < t) : StrictMono (widen l t) := by
  intro x y h
  unfold widen
  split_ifs <;> linarith

lemma moved_link (ho : StrictMono φ) :
    moved φ e ∈ links (A.image φ) ↔ e ∈ links A := by
  rw [link_order,link_order]
  have hit (x : ℝ) : φ x ∈ A.image φ ↔ x ∈ A := by
    simp [Finset.mem_image,ho.injective.eq_iff]
  simp only [moved,hit,ho.lt_iff_lt]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · exact fun h x hx ht hu => h (φ x) (Finset.mem_image_of_mem _ hx) (ho ht) (ho hu)
  intro h y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact fun hl hr => h x hx (ho.lt_iff_lt.mp hl) (ho.lt_iff_lt.mp hr)

lemma moved_links (ho : StrictMono φ) (A : Finset ℝ) :
    links (A.image φ) = (links A).image (moved φ) := by
  ext e
  rw [Finset.mem_image]
  constructor
  · intro h
    obtain ⟨hl,hr,_⟩ := link_order.mp h
    obtain ⟨x,hx,h1⟩ := Finset.mem_image.mp hl
    obtain ⟨y,hy,h2⟩ := Finset.mem_image.mp hr
    have h3 : moved φ (x,y) = e := Prod.ext h1 h2
    exact ⟨(x,y),(moved_link ho).mp (h3.symm ▸ h),h3⟩
  rintro ⟨f,hf,rfl⟩
  exact (moved_link ho).mpr hf

lemma separate_links (he : e ∈ links A) (hf : f ∈ links A) (hne : f ≠ e) :
    f.2 ≤ e.1 ∨ e.2 ≤ f.1 := by
  obtain ⟨h1,h2,ho,h⟩ := link_order.mp he
  obtain ⟨h3,h4,hp,k⟩ := link_order.mp hf
  by_contra! hh
  apply hne
  apply Prod.ext
  · rcases lt_trichotomy f.1 e.1 with hu|hu|hu
    · exact False.elim (k e.1 h1 hu hh.1)
    · exact hu
    exact False.elim (h f.1 h3 hu hh.2)
  rcases lt_trichotomy f.2 e.2 with hu|hu|hu
  · exact False.elim (h f.2 h4 hh.1 hu)
  · exact hu
  exact False.elim (k e.2 h2 hh.2 hu)

lemma widen_same (he : e ∈ links A) (hf : f ∈ links A) (hne : f ≠ e) (t : ℝ) :
    extent (moved (widen e.1 t) f) = extent f := by
  have h1 := (link_order.mp he).2.2.1
  have h2 := (link_order.mp hf).2.2.1
  simp only [extent,moved,widen]
  rcases separate_links he hf hne with h|h <;> split_ifs <;> linarith

lemma widen_more (he : e ∈ links A) (t : ℝ) :
    extent (moved (widen e.1 t) e) = extent e+t := by
  simp only [extent,moved,widen,if_pos le_rfl,if_neg (link_order.mp he).2.2.1.not_ge]
  ring

structure Longest (A : Finset ℝ) (e : ℝ × ℝ) : Prop where
  edge : e ∈ links A
  longest : ∀ f ∈ links A, extent f ≤ extent e

lemma Longest.preserve (h : Longest A e) (ht : 0 < t)
    (hf : f ∈ links A) (hg : g ∈ links A)
    (hx : extent (moved (widen e.1 t) f) = extent (moved (widen e.1 t) g)) :
    extent f = extent g := by
  by_cases hv : f = e
  · subst f
    by_cases hu : g = e
    · rw [hu]
    rw [widen_more h.edge,widen_same h.edge hg hu] at hx
    linarith [h.longest _ hg]
  by_cases hu : g = e
  · subst g
    rw [widen_more h.edge,widen_same h.edge hf hv] at hx
    linarith [h.longest _ hf]
  rwa [widen_same h.edge hf hv,widen_same h.edge hg hu] at hx


end MMSE
