import AKChecks

/-! # Certified first-order bounds on a closed ball -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


namespace Witness

def box := Metric.closedBall point radius

lemma R_pos : 0 < R := by unfold R; positivity
lemma Λ_pos : 0 < Λ := mul_pos (by norm_num) (weight_pos 7)
lemma radius_pos : 0 < radius := inv_pos.mpr (Nat.cast_pos.mpr R_pos)

lemma radius_lt : radius < 1 := by
  apply (inv_lt_one₀ (Nat.cast_pos.mpr R_pos)).2
  exact_mod_cast (by decide +kernel : 1 < R)

lemma point_mem : point ∈ box := Metric.mem_closedBall_self radius_pos.le

lemma norm_point {x : Point} (hx : x ∈ box) : ‖x-point‖ ≤ radius :=
  (dist_eq_norm x point) ▸ (Metric.mem_closedBall.mp hx)

lemma cast_abs (v : ℤ) : (v.natAbs:ℝ) = |(v:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]

end Witness

open Witness

namespace Stamp

def grad (s : Stamp) (u : Point) : ℝ := ∑ i, (s.gradient i:ℝ) * u i

variable {s t : Stamp} {f g : Point → ℝ} {x y : Point}

/-- First-order expansion with an error that is Lipschitz in the two inputs. -/
structure Valid (s : Stamp) (f : Point → ℝ) : Prop where
  at_point : f point = (s.center:ℝ)
  center_le : |(s.center:ℝ)| ≤ s.mag
  grad_le : ∀ u, |s.grad u| ≤ s.mag * ‖u‖
  error : ∀ x ∈ box, ∀ y ∈ box,
    |f x - f y - s.grad (x-y)| ≤ s.mag * Witness.radius * ‖x-y‖

lemma Valid.lipschitz (h : s.Valid f) (hx : x ∈ box) (hy : y ∈ box) :
    |f x - f y| ≤ 2*s.mag * ‖x-y‖ := by
  have hg := (abs_add_le (f x - f y - s.grad (x-y)) (s.grad (x-y))).trans
    (add_le_add (h.error x hx y hy) (h.grad_le _))
  rw [sub_add_cancel] at hg
  have hb : (s.mag:ℝ)*Witness.radius ≤ s.mag := mul_le_of_le_one_right (by positivity) radius_lt.le
  linarith only [hg,mul_le_mul_of_nonneg_right hb (norm_nonneg (x-y))]

lemma Valid.offset (h : s.Valid f) (hx : x ∈ box) :
    |f x - s.center| ≤ 2*s.mag * Witness.radius := by
  rw [← h.at_point]
  exact (h.lipschitz hx point_mem).trans
    (mul_le_mul_of_nonneg_left (norm_point hx) (by positivity))

lemma grad_add (s t : Stamp) (u : Point) : (s+t).grad u = s.grad u + t.grad u := by
  change (∑ i, ((s.gradient i + t.gradient i:ℤ):ℝ) * u i) = _
  simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,grad]

lemma grad_sub (s t : Stamp) (u : Point) : (s-t).grad u = s.grad u - t.grad u := by
  change (∑ i, ((s.gradient i - t.gradient i:ℤ):ℝ) * u i) = _
  simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,grad]

lemma grad_scale (k : ℤ) (s : Stamp) (u : Point) : (k • s).grad u = k*s.grad u := by
  change (∑ i, ((k*s.gradient i:ℤ):ℝ) * u i) = _
  simp only [Int.cast_mul,mul_assoc,grad,Finset.mul_sum]

lemma grad_mul (s t : Stamp) (u : Point) :
    (s*t).grad u = s.center*t.grad u + t.center*s.grad u := by
  change (∑ i, ((s.center*t.gradient i + t.center*s.gradient i:ℤ):ℝ)*u i) = _
  simp only [Int.cast_mul,Int.cast_add,add_mul,mul_assoc,grad,Finset.sum_add_distrib,
    Finset.mul_sum]

lemma valid_zero : Valid 0 0 := by
  have hr := radius_pos
  have hg (u : Point) : (0:Stamp).grad u = 0 := by
    change (∑ i, ((0:ℤ):ℝ)*u i) = _
    simp
  have hc : (0:Stamp).center = 0 := rfl
  exact ⟨by simp [hc],by simp [hc],fun _ => by rw [hg,abs_zero]; positivity,
    fun _ _ _ _ => by simp only [Pi.zero_apply,sub_zero,hg,abs_zero]; positivity⟩

lemma valid_one : Valid 1 1 := by
  have hr := radius_pos
  have hg (u : Point) : (1:Stamp).grad u = 0 := by
    change (∑ i, ((0:ℤ):ℝ)*u i) = _
    simp
  have hc : (1:Stamp).center = 1 := rfl
  have hm : (1:Stamp).mag = 1 := rfl
  exact ⟨by simp [hc],by simp [hc,hm],fun _ => by rw [hg,abs_zero]; positivity,
    fun _ _ _ _ => by simp only [Pi.one_apply,sub_self,hg,abs_zero]; positivity⟩

end Stamp


end Three

end MMSE
