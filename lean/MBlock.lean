import MBinaryID

/-! # Minimized finite-block losses -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

def center (S : Finset ℝ) (w : ℝ → ℝ) := (∑ x ∈ S, w x*x)/(∑ x ∈ S, w x)
def atPoint (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) := ∑ x ∈ S, w x*(x-t)^2
def energy (S : Finset ℝ) (w : ℝ → ℝ) := atPoint S w (center S w)

lemma at_insert (hx : x ∉ S) (w : ℝ → ℝ) (t : ℝ) :
    atPoint (insert x S) w t = w x*(x-t)^2+atPoint S w t := Finset.sum_insert hx

lemma at_formula (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) :
    atPoint S w t = (∑ x ∈ S, w x*x^2)-2*(∑ x ∈ S, w x*x)*t+(∑ x ∈ S, w x)*t^2 := by
  rw [atPoint,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma center_mul (hw : ∀ x ∈ S, 0 < w x) :
    center S w * (∑ x ∈ S, w x) = ∑ x ∈ S, w x*x := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  exact div_mul_cancel₀ _ (Finset.sum_pos hw h).ne'

lemma block_complete (hw : ∀ x ∈ S, 0 < w x) (t : ℝ) :
    atPoint S w t = energy S w+(∑ x ∈ S, w x)*(center S w-t)^2 := by
  rw [energy,at_formula,at_formula,←center_mul hw]
  ring

lemma energy_min (hw : ∀ x ∈ S, 0 < w x) (t : ℝ) : energy S w ≤ atPoint S w t := by
  rw [block_complete hw t]
  exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg (fun x hx => (hw x hx).le))
    (sq_nonneg _))

lemma energy_tight (hw : ∀ x ∈ S, 0 < w x) (hs : S.Nonempty)
    (he : atPoint S w t ≤ energy S w) : center S w = t := by
  by_contra h
  rw [block_complete hw] at he
  exact (lt_add_of_pos_right _ (mul_pos (Finset.sum_pos hw hs)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))).not_ge he

lemma energy_nn (hw : ∀ x ∈ S, 0 < w x) : 0 ≤ energy S w :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx).le (sq_nonneg _)

lemma center_ge (hw : ∀ x ∈ S, 0 < w x) (hs : S.Nonempty) (hl : ∀ x ∈ S, l ≤ x) :
    l ≤ center S w := by
  rw [center,le_div_iff₀ (Finset.sum_pos hw hs),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [mul_comm l]
  exact mul_le_mul_of_nonneg_left (hl _ hx) (hw _ hx).le

lemma center_lt (hw : ∀ x ∈ S, 0 < w x) (hs : S.Nonempty) (hr : ∀ x ∈ S, x < r) :
    center S w < r := by
  rw [center,div_lt_iff₀ (Finset.sum_pos hw hs),Finset.mul_sum]
  refine Finset.sum_lt_sum_of_nonempty hs fun x hx => ?_
  rw [mul_comm r]
  exact mul_lt_mul_of_pos_left (hr _ hx) (hw _ hx)

lemma energy_scale (hw : ∀ x ∈ S, 0 < w x) (hc : 0 < c) (he : ∀ x ∈ S, v x = c*w x) :
    energy S v = c*energy S w := by
  have hv (x) (hx : x ∈ S) : 0 < v x := by rw [he x hx];exact mul_pos hc (hw _ hx)
  have ht (t) : atPoint S v t = c*atPoint S w t := by
    rw [atPoint,atPoint,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [he _ hx,mul_assoc]
  apply le_antisymm
  · exact (energy_min hv (center S w)).trans_eq (ht _)
  unfold energy
  rw [ht]
  exact mul_le_mul_of_nonneg_left (energy_min hw _) hc.le

@[simp] lemma energy_empty (w : ℝ → ℝ) : energy ∅ w = 0 := by simp [energy,atPoint]

lemma energy_single (hx : 0 < w x) : energy {x} w = 0 := by
  have hw : ∀ y ∈ ({x} : Finset ℝ), 0 < w y := by simpa
  exact le_antisymm ((energy_min hw x).trans_eq (by simp [atPoint])) (energy_nn hw)


end MMSE
