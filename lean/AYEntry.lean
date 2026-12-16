import AYChecks

/-! # A value and derivative majorant for the nine-coordinate certificate -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp



namespace Certificate

def box := Metric.closedBall point radius

lemma R_pos : 0 < R := by unfold R; positivity
lemma Λ_pos : 0 < Λ := mul_pos (by norm_num) (weight_pos 6)
lemma radius_pos : 0 < radius := inv_pos.mpr (Nat.cast_pos.mpr R_pos)

lemma radius_lt : radius < 1 := by
  apply (inv_lt_one₀ (Nat.cast_pos.mpr R_pos)).2
  exact_mod_cast (by decide +kernel : 1 < R)

lemma point_mem : point ∈ box := Metric.mem_closedBall_self radius_pos.le

lemma norm_point {x : Nine} (hx : x ∈ box) : ‖x-point‖ ≤ radius :=
  (dist_eq_norm x point) ▸ (Metric.mem_closedBall.mp hx)

lemma cast_abs (v : ℤ) : (v.natAbs:ℝ) = |(v:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]

end Certificate

open Certificate

namespace Entry

def grad (s : Entry) (u : Nine) : ℝ := ∑ i, (s.gradient i:ℝ) * u i

variable {s t : Entry} {f g : Nine → ℝ} {x y : Nine}

/-- First-order expansion with an error that is Lipschitz in the two inputs. -/
structure Valid (s : Entry) (f : Nine → ℝ) : Prop where
  at_point : f point = (s.center:ℝ)
  center_le : |(s.center:ℝ)| ≤ s.mag
  grad_le : ∀ u, |s.grad u| ≤ s.mag * ‖u‖
  error : ∀ x ∈ box, ∀ y ∈ box,
    |f x - f y - s.grad (x-y)| ≤ s.mag * Certificate.radius * ‖x-y‖

lemma Valid.lipschitz (h : s.Valid f) (hx : x ∈ box) (hy : y ∈ box) :
    |f x - f y| ≤ 2*s.mag * ‖x-y‖ := by
  have hg := (abs_add_le (f x - f y - s.grad (x-y)) (s.grad (x-y))).trans
    (add_le_add (h.error x hx y hy) (h.grad_le _))
  rw [sub_add_cancel] at hg
  have hb : (s.mag:ℝ)*Certificate.radius ≤ s.mag := mul_le_of_le_one_right (by positivity) radius_lt.le
  linarith only [hg,mul_le_mul_of_nonneg_right hb (norm_nonneg (x-y))]

lemma Valid.offset (h : s.Valid f) (hx : x ∈ box) :
    |f x - s.center| ≤ 2*s.mag * Certificate.radius := by
  rw [← h.at_point]
  exact (h.lipschitz hx point_mem).trans
    (mul_le_mul_of_nonneg_left (norm_point hx) (by positivity))

lemma grad_add (s t : Entry) (u : Nine) : (s+t).grad u = s.grad u + t.grad u := by
  change (∑ i, ((s.gradient i + t.gradient i:ℤ):ℝ) * u i) = _
  simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,grad]

lemma grad_sub (s t : Entry) (u : Nine) : (s-t).grad u = s.grad u - t.grad u := by
  change (∑ i, ((s.gradient i - t.gradient i:ℤ):ℝ) * u i) = _
  simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,grad]

lemma grad_scale (k : ℤ) (s : Entry) (u : Nine) : (k • s).grad u = k*s.grad u := by
  change (∑ i, ((k*s.gradient i:ℤ):ℝ) * u i) = _
  simp only [Int.cast_mul,mul_assoc,grad,Finset.mul_sum]

lemma grad_mul (s t : Entry) (u : Nine) :
    (s*t).grad u = s.center*t.grad u + t.center*s.grad u := by
  change (∑ i, ((s.center*t.gradient i + t.center*s.gradient i:ℤ):ℝ)*u i) = _
  simp only [Int.cast_mul,Int.cast_add,add_mul,mul_assoc,grad,Finset.sum_add_distrib,
    Finset.mul_sum]

lemma valid_zero : Valid 0 0 := by
  have hr := radius_pos
  have hg (u : Nine) : (0:Entry).grad u = 0 := by
    change (∑ i, ((0:ℤ):ℝ)*u i) = _
    simp
  have hc : (0:Entry).center = 0 := rfl
  exact ⟨by simp [hc],by simp [hc],fun _ => by rw [hg,abs_zero]; positivity,
    fun _ _ _ _ => by simp only [Pi.zero_apply,sub_zero,hg,abs_zero]; positivity⟩

lemma valid_one : Valid 1 1 := by
  have hr := radius_pos
  have hg (u : Nine) : (1:Entry).grad u = 0 := by
    change (∑ i, ((0:ℤ):ℝ)*u i) = _
    simp
  have hc : (1:Entry).center = 1 := rfl
  have hm : (1:Entry).mag = 1 := rfl
  exact ⟨by simp [hc],by simp [hc,hm],fun _ => by rw [hg,abs_zero]; positivity,
    fun _ _ _ _ => by simp only [Pi.one_apply,sub_self,hg,abs_zero]; positivity⟩

end Entry


namespace Entry

open Certificate

variable {s t : Entry} {f g : Nine → ℝ} {x y : Nine}

lemma Valid.add (h : s.Valid f) (k : t.Valid g) : (s+t).Valid (f+g) := by
  have hm : (s+t).mag = s.mag + t.mag := rfl
  have hc : (s+t).center = s.center + t.center := rfl
  refine ⟨by simp [hc,h.at_point,k.at_point],?_,fun u => ?_,fun x hx y hy => ?_⟩
  · rw [hc,hm,Int.cast_add,Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add h.center_le k.center_le)
  · rw [grad_add,hm,Nat.cast_add,add_mul]
    exact (abs_add_le ..).trans (add_le_add (h.grad_le _) (k.grad_le _))
  simp only [Pi.add_apply,grad_add,hm,Nat.cast_add,add_mul]
  rw [show f x + g x - (f y + g y) - (s.grad (x-y)+t.grad (x-y)) =
    (f x-f y-s.grad (x-y))+(g x-g y-t.grad (x-y)) by ring]
  exact (abs_add_le ..).trans (add_le_add (h.error x hx y hy) (k.error x hx y hy))

lemma Valid.sub (h : s.Valid f) (k : t.Valid g) : (s-t).Valid (f-g) := by
  have hm : (s-t).mag = s.mag + t.mag := rfl
  have hc : (s-t).center = s.center - t.center := rfl
  refine ⟨by simp [hc,h.at_point,k.at_point],?_,fun u => ?_,fun x hx y hy => ?_⟩
  · rw [hc,hm,Int.cast_sub,Nat.cast_add]
    exact (abs_sub ..).trans (add_le_add h.center_le k.center_le)
  · rw [grad_sub,hm,Nat.cast_add,add_mul]
    exact (abs_sub ..).trans (add_le_add (h.grad_le _) (k.grad_le _))
  simp only [Pi.sub_apply,grad_sub,hm,Nat.cast_add,add_mul]
  rw [show f x - g x - (f y - g y) - (s.grad (x-y)-t.grad (x-y)) =
    (f x-f y-s.grad (x-y))-(g x-g y-t.grad (x-y)) by ring]
  exact (abs_sub ..).trans (add_le_add (h.error x hx y hy) (k.error x hx y hy))

lemma Valid.scale (h : s.Valid f) (a : ℤ) : (a • s).Valid (a • f) := by
  have hm : (a • s).mag = a.natAbs*s.mag := rfl
  have hc : (a • s).center = a*s.center := rfl
  refine ⟨by simp [hc,h.at_point,zsmul_eq_mul],?_,fun u => ?_,fun x hx y hy => ?_⟩
  · rw [hc,hm,Int.cast_mul,Nat.cast_mul,cast_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left h.center_le (abs_nonneg _)
  · rw [grad_scale,hm,Nat.cast_mul,cast_abs,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.grad_le _) (abs_nonneg _)
  simp only [Pi.smul_apply,zsmul_eq_mul,grad_scale,hm,Nat.cast_mul,cast_abs]
  rw [← mul_sub,← mul_sub,abs_mul,mul_assoc,mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.error x hx y hy) (abs_nonneg (a:ℝ))

lemma abs_product {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma Valid.mul (h : s.Valid f) (k : t.Valid g) : (s*t).Valid (f*g) := by
  have hm : (s*t).mag = 10*s.mag*t.mag := rfl
  have hc : (s*t).center = s.center*t.center := rfl
  refine ⟨by simp [hc,h.at_point,k.at_point],?_,fun u => ?_,fun x hx y hy => ?_⟩
  · rw [hc,hm,Int.cast_mul]
    refine (abs_product h.center_le k.center_le).trans ?_
    push_cast
    linarith only [show 0 ≤ (s.mag:ℝ) * t.mag by positivity]
  · rw [grad_mul,hm]
    refine (abs_add_le ..).trans ((add_le_add (abs_product h.center_le (k.grad_le u))
      (abs_product k.center_le (h.grad_le u))).trans ?_)
    push_cast
    linarith only [show 0 ≤ (s.mag:ℝ) * t.mag * ‖u‖ by positivity]
  simp only [Pi.mul_apply,grad_mul,hm]
  rw [show f x*g x - f y*g y - (s.center*t.grad (x-y) + t.center*s.grad (x-y)) =
    s.center*(g x-g y-t.grad (x-y)) + t.center*(f x-f y-s.grad (x-y)) +
    ((f x-s.center)*(g x-g y) + (g y-t.center)*(f x-f y)) by ring]
  have h₁ := (abs_add_le ..).trans (add_le_add
    (abs_product h.center_le (k.error x hx y hy)) (abs_product k.center_le (h.error x hx y hy)))
  have h₂ := (abs_add_le ..).trans (add_le_add (abs_product (h.offset hx) (k.lipschitz hx hy))
    (abs_product (k.offset hy) (h.lipschitz hx hy)))
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq ?_)
  push_cast
  ring

lemma compatible : Table.Compatible Valid :=
  ⟨valid_zero,valid_one,Valid.add,Valid.sub,Valid.mul,fun k _ _ h => h.scale k⟩

end Entry

end Sharp

end Three

end MMSE
