import AKStamp

/-! # Closure of the coefficient certificates under arithmetic -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Stamp

open Witness

variable {s t : Stamp} {f g : Point → ℝ} {x y : Point}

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

end Stamp


end Three

end MMSE
