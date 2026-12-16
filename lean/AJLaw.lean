import AJNodes

/-! # The probability weights of the three Jacobi sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


def Triple.w (p : Triple ℝ) (x : ℝ) := (1+x^2+(p.quad x)^2/p.b)⁻¹

namespace Spectrum

variable {p : Triple ℝ} (A : Spectrum p)

def S : Finset ℝ := Finset.univ.image A.site

lemma card : A.S.card = 3 := by
  rw [S,Finset.card_image_of_injective _ A.distinct]
  simp

lemma nonempty : A.S.Nonempty := Finset.card_pos.mp (by rw [A.card]; decide)

lemma eq_zero {x : ℝ} (hx : x ∈ A.S) : p.cubic x = 0 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact A.root i

include A in
lemma positive_weight (x : ℝ) : 0 < p.w x := by
  have := A.positive
  unfold Triple.w
  positivity

def X : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i => ![1,A.site i,p.quad (A.site i)]

def Y : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j i => p.w (A.site i) * ![1,A.site i,p.quad (A.site i)/p.b] j

lemma orthogonal {x y : ℝ} (hx : p.cubic x = 0) (hy : p.cubic y = 0)
    (hne : x ≠ y) (hb : 0 < p.b) :
    1+x*y+p.quad x*p.quad y/p.b = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero]
  field_simp
  unfold Triple.cubic Triple.quad at *
  linear_combination (y^2-p.a*y-1)*hx - (x^2-p.a*x-1)*hy

lemma inverse : A.X * A.Y = 1 := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
  change 1*(p.w (A.site j)*1) + A.site i*(p.w (A.site j)*A.site j) +
    p.quad (A.site i)*(p.w (A.site j)*(p.quad (A.site j)/p.b)) = _
  rw [show 1*(p.w (A.site j)*1) + A.site i*(p.w (A.site j)*A.site j) +
    p.quad (A.site i)*(p.w (A.site j)*(p.quad (A.site j)/p.b)) =
    p.w (A.site j)*(1 + A.site i*A.site j + p.quad (A.site i)*p.quad (A.site j)/p.b)
    by ring]
  split
  · next h =>
    subst j
    rw [← sq,← sq,Triple.w]
    have := A.positive
    exact inv_mul_cancel₀ (by positivity)
  · next h =>
    rw [orthogonal (A.root i) (A.root j) (A.distinct.ne h) A.positive,mul_zero]

lemma row (j : Fin 3) :
    ∑ x ∈ A.S, p.w x * ![1,x,p.quad x] j = if (0:Fin 3) = j then 1 else 0 := by
  have h : A.Y*A.X = 1 := mul_eq_one_comm.mp A.inverse
  have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 j) h
  change (A.Y*A.X) 0 j = (1:Matrix (Fin 3) (Fin 3) ℝ) 0 j at e
  rw [Matrix.mul_apply,Matrix.one_apply] at e
  rw [S,Finset.sum_image A.distinct.injOn,← e]
  apply Finset.sum_congr rfl
  intro i _
  change p.w _ * _ = p.w (A.site i) * 1 * _
  rw [mul_one]
  rfl

lemma total : ∑ x ∈ A.S, p.w x = 1 := by
  simpa using A.row 0

lemma mean : ∑ x ∈ A.S, p.w x * x = 0 := by
  simpa using A.row 1

lemma quadratic : ∑ x ∈ A.S, p.w x * p.quad x = 0 := by
  simpa only [Matrix.cons_val,if_neg (by decide : (0:Fin 3) ≠ 2)] using A.row 2

def law := atomic A.S p.w

lemma pos (x : ℝ) (_hx : x ∈ A.S) : 0 < p.w x := A.positive_weight x

instance probability : IsProbabilityMeasure A.law := atomic_prob A.pos A.total

lemma support : A.law.support = ↑A.S := atomic_support A.pos

lemma finite : A.law.support.Finite := by rw [A.support]; exact A.S.finite_toSet

lemma ncard : A.law.support.ncard = 3 := by rw [A.support,Set.ncard_coe_finset,A.card]

lemma mmse_eq (s : ℝ) : mmse A.law s = blockMM A.S p.w s := atomic_mmse A.pos A.total s

end Spectrum


end Three

end MMSE
