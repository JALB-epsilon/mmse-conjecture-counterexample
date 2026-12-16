import UGSetup

/-! # Positive affine copies of finite clouds -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}

def affine (c a x : ℝ) := c + a*x

lemma inverse_affine (ha : 0 < a) (c x : ℝ) : (affine c a x - c) / a = x := by
  unfold affine
  field_simp
  ring

lemma affine_inverse (ha : 0 < a) (c x : ℝ) : affine c a ((x-c)/a) = x := by
  unfold affine
  field_simp
  ring

lemma affine_injective (ha : 0 < a) (c : ℝ) : Function.Injective (affine c a) :=
  Function.LeftInverse.injective (g := fun x => (x-c)/a) (inverse_affine ha c)

def copyCloud (P : Cloud) (c : ℝ) (ha : 0 < a) (hu : 0 < u) : Cloud where
  S := P.S.image (affine c a)
  w := fun x => u * P.w ((x-c)/a)
  nonempty := P.nonempty.image _
  pos := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [inverse_affine ha]
    exact mul_pos hu (P.pos z hz)
  off := by
    intro x hx
    rw [P.off ((x-c)/a) (fun h => hx (Finset.mem_image.mpr
      ⟨(x-c)/a,h,affine_inverse ha c x⟩)),mul_zero]

lemma copy_support (P : Cloud) (c : ℝ) (ha : 0 < a) (hu : 0 < u) :
    (copyCloud P c ha hu).S = P.S.image (affine c a) := rfl

lemma copy_weight (P : Cloud) (c : ℝ) (ha : 0 < a) (hu : 0 < u) (x : ℝ) :
    (copyCloud P c ha hu).w (affine c a x) = u * P.w x := by
  simp only [copyCloud,inverse_affine ha]

lemma copy_total (P : Cloud) (c : ℝ) (ha : 0 < a) (hu : 0 < u) :
    (copyCloud P c ha hu).total = u * P.total := by
  rw [Cloud.total,Cloud.total,copy_support,Finset.sum_image (affine_injective ha c).injOn,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => copy_weight P c ha hu x)

lemma copy_moment (P : Cloud) (c : ℝ) (ha : 0 < a) (hu : 0 < u) (k : ℕ) :
    (copyCloud P c ha hu).moment k =
      ∑ j ∈ Finset.range (k+1), u * a^j * c^(k-j) * (k.choose j : ℝ) * P.moment j := by
  rw [Cloud.moment,copy_support,Finset.sum_image (affine_injective ha c).injOn]
  simp only [copy_weight]
  simp only [show ∀ x, affine c a x = a*x+c from fun _ => add_comm _ _,
    add_pow,mul_pow,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cloud.moment,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma copy_radius (h : ∀ x ∈ P.S, |x-0| ≤ d) (c : ℝ)
    (ha : 0 < a) (hu : 0 < u) :
    ∀ x ∈ (copyCloud P c ha hu).S, |x-c| ≤ a*d := by
  intro x hx
  obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
  rw [affine,add_sub_cancel_left,abs_mul,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (by simpa using h x hx') ha.le

lemma copy_matched (h : P.Matched Q 0 d m) (c : ℝ)
    (ha : 0 < a) (hu : 0 < u) :
    (copyCloud P c ha hu).Matched (copyCloud Q c ha hu) c (a*d) m := by
  refine ⟨copy_radius h.left c ha hu,copy_radius h.right c ha hu,?_⟩
  intro k hk
  rw [copy_moment,copy_moment]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h.moments j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hk)]

lemma copy_spaced (h : P.Spaced 1) (c : ℝ) (ha : 0 < a) (hu : 0 < u) :
    (copyCloud P c ha hu).Spaced a := by
  intro x hx y hy hne
  obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hy
  have hxy : x ≠ y := fun e => hne (congrArg _ e)
  rw [affine,affine,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos ha]
  exact le_mul_of_one_le_right ha.le (h x hx' y hy' hxy)

end Placement

end Inverse

end MMSE
