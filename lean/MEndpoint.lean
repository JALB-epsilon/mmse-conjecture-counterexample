import MBlock

/-! # Strict positivity of the endpoint difference by comparison of minimizers -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

lemma center_gt (hw : ∀ x ∈ S, 0 < w x) (hs : S.Nonempty) (hl : ∀ x ∈ S, l < x) :
    l < center S w := by
  rw [center,lt_div_iff₀ (Finset.sum_pos hw hs),Finset.mul_sum]
  refine Finset.sum_lt_sum_of_nonempty hs fun x hx => ?_
  rw [mul_comm l]
  exact mul_lt_mul_of_pos_left (hl _ hx) (hw _ hx)

lemma energy_add_strict (hw : ∀ x ∈ S, 0 < w x) (hx : x ∉ S) (hp : 0 < w x)
    (hu : u*(∑ z ∈ S, w z) = ∑ z ∈ S, w z*z) (he : energy S w = atPoint S w u)
    (hne : u ≠ x) : energy (insert x S) w < w x*(x-u)^2+energy S w := by
  have hi : ∀ z ∈ insert x S, 0 < w z := by simpa [hp] using hw
  rw [he,←at_insert hx]
  by_contra! h
  have hh := energy_tight hi (Finset.insert_nonempty _ _) h
  have hz := center_mul hi
  rw [hh,Finset.sum_insert hx,Finset.sum_insert hx,mul_add,hu] at hz
  exact hne (mul_left_cancel₀ hp.ne' (by linarith))

lemma inside_center (hw : ∀ x ∈ S, 0 < w x) (hlr : l < r)
    (hl : ∀ x ∈ S, l < x) (hr : ∀ x ∈ S, x < r) :
    ∃ u : ℝ, l < u ∧ u < r ∧ u*(∑ z ∈ S, w z) = ∑ z ∈ S, w z*z ∧
      energy S w = atPoint S w u := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    exact ⟨(l+r)/2,by linarith,by linarith,by simp,by simp [atPoint]⟩
  exact ⟨_,center_gt hw h hl,center_lt hw h hr,center_mul hw,rfl⟩

theorem energy_endpoints (hw : ∀ x ∈ S, 0 < w x) (hp : 0 < w l) (hq : 0 < w r)
    (hlr : l < r) (hl : ∀ x ∈ S, l < x) (hr : ∀ x ∈ S, x < r) :
    energy (insert l S) w+energy (insert r S) w <
      energy (insert l (insert r S)) w+energy S w := by
  have h1 : l ∉ S := fun hm => (hl _ hm).false
  have h2 : r ∉ S := fun hm => (hr _ hm).false
  have h3 : l ∉ insert r S := by simp [h1,hlr.ne]
  have hi : ∀ x ∈ insert l S, 0 < w x := by simpa [hp] using hw
  have hj : ∀ x ∈ insert r S, 0 < w x := by simpa [hq] using hw
  obtain ⟨v,hv,hv',hu,he⟩ := inside_center hw hlr hl hr
  let t := center (insert l (insert r S)) w
  have ha : energy (insert l (insert r S)) w =
      w l*(l-t)^2+w r*(r-t)^2+atPoint S w t := by
    change atPoint _ _ t = _
    rw [at_insert h3,at_insert h2,add_assoc]
  rw [ha]
  rcases le_total t v with h|h
  · have hb := energy_min hi t
    rw [at_insert h1] at hb
    have hc := energy_add_strict hw h2 hq hu he hv'.ne
    linarith [mul_le_mul_of_nonneg_left (show (r-v)^2 ≤ (r-t)^2 by nlinarith) hq.le]
  have hb := energy_min hj t
  rw [at_insert h2] at hb
  have hc := energy_add_strict hw h1 hp hu he hv.ne'
  linarith [mul_le_mul_of_nonneg_left (show (l-v)^2 ≤ (l-t)^2 by nlinarith) hp.le]


end MMSE
