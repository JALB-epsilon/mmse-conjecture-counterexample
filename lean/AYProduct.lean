import AYBounds

/-! # The strict inequality of nearest-pair weight products -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

lemma den_pos {p : Triple ℝ} (hb : 0 < p.b) (t : ℝ) : 0 < den p t := by
  rw [den,← sq,← sq]
  positivity

lemma weight_formula {p : Triple ℝ} (hb : 0 < p.b) (t : ℝ) : p.w t = p.b / den p t := by
  rw [Triple.w,show 1+t^2+p.quad t^2/p.b = den p t/p.b by
    unfold den
    field_simp,inv_div]

namespace Certificate

lemma eval_pair (x : Nine) (p : Triple ℝ) (i j : Fin 9)
    (hb : vars i x = (D:ℝ)^2*p.b)
    (ha : vars 0 x = (D:ℝ)*p.a) (ht : vars j x = (D:ℝ)*x j) :
    pairPart (vars 0) (vars i) (vars j) x = (D:ℝ)^4 * den p (x j) := by
  simp only [pairPart,squarePart,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,
    ha,hb,ht,den,Triple.quad]
  simp only [zsmul_eq_mul]
  push_cast
  ring

lemma heavier_iff (x : Nine) (hb : 0 < (left9 x).b) (hd : 0 < (right9 x).b) :
    0 < heavier vars x ↔
      (right9 x).w (x 7)*(right9 x).w (x 8) < (left9 x).w (x 5)*(left9 x).w (x 6) := by
  have hv : vars 1 x = (D:ℝ)^2*(left9 x).b := by simp [vars,scale9,unit9,left9,left,trunk]
  have hw : vars 3 x = (D:ℝ)^2*(right9 x).b := by simp [vars,scale9,unit9,right9,right,trunk]
  rw [weight_formula hd,weight_formula hd,weight_formula hb,weight_formula hb,
    div_mul_div_comm,div_mul_div_comm,div_lt_div_iff₀ (mul_pos (den_pos hd _) (den_pos hd _))
      (mul_pos (den_pos hb _) (den_pos hb _))]
  have hp : 0 < (D:ℝ)^12 := pow_pos (Nat.cast_pos.mpr D_pos) _
  conv_rhs => rw [← mul_lt_mul_iff_right₀ hp]
  rw [heavier]
  simp only [Pi.sub_apply,Pi.mul_apply,eval_pair x (left9 x) 1 5 hv rfl rfl,
    eval_pair x (left9 x) 1 6 hv rfl rfl,eval_pair x (right9 x) 3 7 hw rfl rfl,
    eval_pair x (right9 x) 3 8 hw rfl rfl,hv,hw,sub_pos]
  ring_nf

variable {x : Nine}

lemma Contact.product (h : Contact x) :
    (right9 x).w (x 7)*(right9 x).w (x 8) < (left9 x).w (x 5)*(left9 x).w (x 6) :=
  (heavier_iff x h.positions.2.1 h.positions.2.2.1).mp h.heavier_pos

lemma Contact.matched (h : Contact x) (n : ℕ) (hn : n < 7) : delta x n = 0 := by
  have hz (i : ℕ) (hi : i < 3) : delta x i = 0 := by
    have hv : Table.difference (trunk vars) i x = 0 :=
      congrFun (Table.early (trunk vars) hi) x
    rw [eval_gap] at hv
    exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_pos.mpr (weight_pos _)).ne'
  by_cases h3 : n < 3
  · exact hz _ h3
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl|rfl|rfl|rfl
  · exact h.solved 0
  · exact h.solved 1
  · exact h.solved 2
  exact h.solved 3

end Certificate

end Sharp

end Three

end MMSE
