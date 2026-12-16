import MSharp

/-! # Endpoint contributions of arbitrary finite intervals -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C h q p : ℝ} {e f : ℝ × ℝ}

def diff (S : Finset ℝ) (w : ℝ → ℝ) (l r : ℝ) :=
  energy (insert l (insert r S)) w + energy S w -
    (energy (insert l S) w + energy (insert r S) w)

lemma energy_mono (hx : x ∉ S) (hw : ∀ z ∈ S, 0 < w z) (hp : 0 < w x) :
    energy S w ≤ energy (insert x S) w := by
  let v := center (insert x S) w
  refine (energy_min hw v).trans ?_
  change _ ≤ atPoint _ _ v
  rw [at_insert hx]
  exact le_add_of_nonneg_left (mul_nonneg hp.le (sq_nonneg _))

lemma center_bounds (hw : ∀ x ∈ S, 0 < w x) (hs : S.Nonempty)
    (hl : ∀ x ∈ S, l ≤ x) (hr : ∀ x ∈ S, x ≤ r) : l ≤ center S w ∧ center S w ≤ r := by
  refine ⟨center_ge hw hs hl,?_⟩
  rw [center,div_le_iff₀ (Finset.sum_pos hw hs),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (hr _ hx) (hw _ hx).le

lemma energy_upper (hw : ∀ x ∈ S, 0 < w x) (hs : S.Nonempty)
    (hl : ∀ x ∈ S, l ≤ x) (hr : ∀ x ∈ S, x ≤ r)
    (hx : x ∉ S) (hp : 0 < w x) (hx' : l ≤ x ∧ x ≤ r) :
    energy (insert x S) w ≤ w x*(r-l)^2+energy S w := by
  have hh : ∀ z ∈ insert x S, 0 < w z := by simpa [hp] using hw
  obtain ⟨h1,h2⟩ := center_bounds hw hs hl hr
  refine (energy_min hh (center S w)).trans ?_
  rw [at_insert hx]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sq_le_sq' (by linarith) (by linarith)) hp.le) le_rfl

structure Inside (S : Finset ℝ) (w : ℝ → ℝ) (l r : ℝ) : Prop where
  hp : 0 < w l
  hq : 0 < w r
  hw : ∀ x ∈ S, 0 < w x
  h : l < r
  hl : ∀ x ∈ S, l < x
  hr : ∀ x ∈ S, x < r

namespace Inside
variable (H : Inside S w l r)
include H

lemma pos : 0 < diff S w l r :=
  sub_pos.mpr (energy_endpoints H.hw H.hp H.hq H.h H.hl H.hr)

lemma front : ∀ x ∈ insert l S, 0 < w x := by simpa [H.hp] using H.hw
lemma back : ∀ x ∈ insert r S, 0 < w x := by simpa [H.hq] using H.hw
lemma both : ∀ x ∈ insert l (insert r S), 0 < w x := by simpa [H.hp] using H.back

lemma bounded : diff S w l r ≤ min (w l) (w r)*(r-l)^2 := by
  have h1 : l ∉ S := fun hx => (H.hl _ hx).false
  have h2 : r ∉ S := fun hx => (H.hr _ hx).false
  have h3 : l ∉ insert r S := by simp [H.h.ne,h1]
  have h4 : r ∉ insert l S := by simp [H.h.ne',h2]
  have hl := H.h.le
  have hl' (x) (hx : x ∈ S) := (H.hl x hx).le
  have hr' (x) (hx : x ∈ S) := (H.hr x hx).le
  have ha := energy_upper H.back (Finset.insert_nonempty _ _)
    (l:=l) (r:=r) (by simpa [hl] using hl') (by simpa using hr')
    h3 H.hp ⟨le_rfl,hl⟩
  have hb := energy_upper H.front (Finset.insert_nonempty _ _)
    (l:=l) (r:=r) (by simpa using hl') (by simpa [hl] using hr')
    h4 H.hq ⟨hl,le_rfl⟩
  rw [Finset.insert_comm] at hb
  unfold diff
  rcases le_total (w l) (w r) with h|h
  · rw [min_eq_left h]
    linarith [energy_mono h1 H.hw H.hp]
  rw [min_eq_right h]
  linarith [energy_mono h2 H.hw H.hq]
end Inside


end MMSE
