import ZData

/-! # Exponential moments at the two extreme sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Model.PoleWork

variable {A B : Model}

lemma entire (A : Model) : EntireRow A.edge := by
  intro k
  unfold edge tilt
  fun_prop

lemma reverse (A : Model) (z : ℂ) : A.edge (-z) 0 = A.mirror.edge z 0 := by
  simp only [edge,tilt,mirror_p,mirror_R,neg_neg,Complex.ofReal_neg,pow_zero,mul_one,
    zero_mul,zero_div,sub_zero,neg_mul,mul_neg,add_comm]

lemma equal_rows (hp : A.p (-A.R) = A.p A.R) : A.mirror.edge = A.edge := by
  funext z k
  simp [edge,tilt,hp]

lemma outer_reverse (A : Model) : A.mirror.outerLoss = A.outerLoss := by
  have he : A.mirror.mirror.edge = A.edge := by
    funext z k
    simp [edge,tilt]
  funext z
  rw [outerLoss,he,outerLoss,add_comm]

private lemma phase_root (A : Model) :
    Complex.exp (2*(A.R:ℂ)*A.root) = -((A.p (-A.R):ℂ) / (A.p A.R:ℂ)) := by
  have hR := Complex.ofReal_ne_zero.mpr A.pos.ne'
  have hp := div_pos (A.mass_pos _ A.left) (A.mass_pos _ A.right)
  rw [root,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hR),Complex.exp_add,
    ←Complex.ofReal_exp,Real.exp_log hp,Complex.exp_pi_mul_I,Complex.ofReal_div,mul_neg_one]

private lemma edge_product (A : Model) (z : ℂ) :
    A.edge z 0 * Complex.exp (A.R*z) =
      (A.p (-A.R):ℂ) + (A.p A.R:ℂ)*Complex.exp (2*(A.R:ℂ)*z) := by
  simp only [edge,tilt,Complex.ofReal_neg,mul_one,pow_zero,zero_mul,zero_div,sub_zero,
    add_mul,mul_assoc,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
  rw [two_mul]

/-- A common zero determines the oriented endpoint mass ratio at a fixed radius. -/
lemma common_zero (hr : A.R = B.R) :
    B.edge A.root 0 = 0 ↔ B.p (-B.R)*A.p A.R = B.p B.R*A.p (-A.R) := by
  have hq := Complex.ofReal_ne_zero.mpr (A.mass_pos _ A.right).ne'
  rw [← mul_eq_zero_iff_right (Complex.exp_ne_zero (B.R*A.root)),edge_product,
    ← hr,phase_root,mul_neg,← sub_eq_add_neg,sub_eq_zero,← mul_div_assoc,
    eq_div_iff hq,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj]

lemma vanishes (A : Model) : A.edge A.root 0 = 0 := (common_zero rfl).mpr (mul_comm _ _)

lemma reverse_ne (hp : A.p (-A.R) ≠ A.p A.R) : A.mirror.edge A.root 0 ≠ 0 := by
  intro h
  have he := (common_zero (A:=A) (B:=A.mirror) rfl).mp h
  simp only [mirror_R,mirror_p,neg_neg,←sq] at he
  exact hp ((sq_eq_sq₀ (A.mass_pos _ A.left).le (A.mass_pos _ A.right).le).mp he.symm)

lemma slope_ne (A : Model) : A.edge A.root 1 ≠ 0 := by
  have h := vanishes A
  simp only [edge,pow_zero,mul_one,add_eq_zero_iff_eq_neg] at h
  have ht : A.tilt 0 A.root A.R ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (A.mass_pos _ A.right).ne') (Complex.exp_ne_zero _)
  simp only [edge,pow_one,h,neg_mul_neg,← two_mul]
  exact mul_ne_zero two_ne_zero (mul_ne_zero ht (Complex.ofReal_ne_zero.mpr A.pos.ne'))

private lemma scale_rows {c : ℝ} (hr : A.R = B.R)
    (hl : B.p (-B.R) = c * A.p (-A.R)) (hr' : B.p B.R = c * A.p A.R)
    (z : ℂ) (k : ℕ) : B.edge z k = (c:ℂ)*A.edge z k := by
  simp only [edge,tilt,hl,hr',Complex.ofReal_mul]
  rw [hr]
  ring

private lemma scale_loss {P Q : Row} {c : ℂ} (hp : P 0 ≠ 0) (hc : c ≠ 0)
    (h : ∀ k, Q k = c*P k) : loss Q = c*loss P := by
  rw [loss,loss,h,h,h]
  field_simp

/-- A shared root forces proportional endpoint losses. A distinct pair has scale different from one. -/
lemma proportional {S : Set ℂ} (h : A.Valid S) (hr : A.R = B.R)
    (hd : ¬ A.SameEnds B) (hz : B.edge A.root 0 = 0) :
    ∃ c : ℂ, c ≠ 1 ∧ ∀ z ∈ S, B.outerLoss z = c*A.outerLoss z := by
  let c := B.p B.R / A.p A.R
  have ha := A.mass_pos _ A.right
  have hc : 0 < c := div_pos (B.mass_pos _ B.right) ha
  have hl : B.p (-B.R) = c * A.p (-A.R) := by
    unfold c
    rw [div_mul_eq_mul_div,eq_div_iff ha.ne']
    exact (common_zero hr).mp hz
  have hr' : B.p B.R = c * A.p A.R := (div_mul_cancel₀ _ ha.ne').symm
  have h1 : c ≠ 1 := by
    intro he
    rw [he,one_mul] at hl hr'
    exact hd ⟨hr,hl.symm,hr'.symm⟩
  refine ⟨c,by exact_mod_cast h1,fun z hz => ?_⟩
  have hn := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [outerLoss,outerLoss,mul_add,scale_loss (h.1 z hz) hn (scale_rows hr hl hr' z)]
  congr 1
  exact scale_loss (h.2 z hz) hn
    (scale_rows (A:=A.mirror) (B:=B.mirror) hr (by simpa using hr') hl z)

end Model.PoleWork

end Low

end MMSE
