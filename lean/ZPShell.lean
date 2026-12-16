import ZPRows

/-! # Detecting the outermost radius where two rows differ -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Model

namespace Shell

variable {A : Model} {S : Set ℂ} {p : ℝ → ℝ} {r : ℝ}

/-- The real and imaginary parts separate the two real coefficients below the first pole. -/
private lemma separate {z : ℂ} {a b : ℝ} (hz : 0 < z.im) (hz' : z.im < π/2)
    (h : (a:ℂ) * Complex.exp (-z) + (b:ℂ) * Complex.exp z = 0) : a = 0 ∧ b = 0 := by
  have hcos := Real.cos_pos_of_mem_Ioo (x := z.im) ⟨by linarith [Real.pi_pos],hz'⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hz (by linarith [Real.pi_pos])
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_re, Complex.neg_re,
    Complex.neg_im, Real.cos_neg, Complex.zero_re, ← mul_assoc, ← add_mul] at hre
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.exp_im, Complex.neg_re,
    Complex.neg_im, Real.sin_neg, Complex.zero_im, ← mul_assoc, mul_neg, ← neg_mul, ← add_mul] at him
  have h₁ := (mul_eq_zero.mp hre).resolve_right hcos.ne'
  have h₂ := (mul_eq_zero.mp him).resolve_right hsin.ne'
  have ha : a * Real.exp (-z.re) = 0 := by linarith
  have hb : b * Real.exp z.re = 0 := by linarith
  exact ⟨(mul_eq_zero.mp ha).resolve_right (Real.exp_pos _).ne',
    (mul_eq_zero.mp hb).resolve_right (Real.exp_pos _).ne'⟩

private lemma pair_nonzero (hr : 0 ≤ r) (hr' : r < A.R)
    (hp : p r ≠ 0 ∨ p (-r) ≠ 0) : pair p r A.root 0 ≠ 0 := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp only [neg_zero, or_self] at hp
    simp [pair,atom,hp]
  have hn : -r ≠ r := by linarith
  have hi : ((r:ℂ)*A.root).im = r * (π/(2*A.R)) := by
    rw [Complex.im_ofReal_mul, root,
      show (2:ℂ)*A.R = ((2*A.R:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im]
    simp
  have hR := A.pos
  have hz : 0 < ((r:ℂ)*A.root).im := by rw [hi]; positivity
  have hz' : ((r:ℂ)*A.root).im < π/2 := by
    rw [hi, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hr' Real.pi_pos]
  intro h
  simp only [pair,Finset.sum_pair hn,atom,pow_zero,mul_one,Complex.ofReal_neg,neg_mul] at h
  have e := separate hz hz' h
  exact hp.elim (fun h => h e.2) (fun h => h e.1)

/-- The outermost nonzero weights fix the first exponential rate and its entire row. -/
theorem leading (hs : IsCompact S) (T : Finset ℝ)
    (hp : ∀ x, x ∉ T → p x = 0) (hx : ∃ x, p x ≠ 0)
    (hint : ∀ x, p x ≠ 0 → |x| < A.R) :
    ∃ (a : ℝ) (V : TraceRow), 0 < a ∧ EntireRow V ∧ V A.root 0 ≠ 0 ∧
      Tracks S a (blend A.R T p) V := by
  let U := T.filter (fun x => p x ≠ 0)
  have hU (x : ℝ) (h : p x ≠ 0) : x ∈ U :=
    Finset.mem_filter.mpr ⟨by_contra (fun hn => h (hp x hn)),h⟩
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,hy'⟩ := U.exists_max_image (fun x => x^2) ⟨x,hU x hx⟩
  have hn := (Finset.mem_filter.mp hy).2
  have hR := hint y hn
  have hm : ∀ x, p x ≠ 0 → x^2 ≤ |y|^2 := by
    rw [sq_abs]
    exact fun x h => hy' x (hU x h)
  have hp' : p |y| ≠ 0 ∨ p (-|y|) ≠ 0 := by
    rcases le_total 0 y with hy | hy
    · left; rwa [abs_of_nonneg hy]
    · right; rwa [abs_of_nonpos hy,neg_neg]
  exact ⟨_,_,half_pos (sub_pos.mpr ((sq_lt_sq₀ (abs_nonneg y) A.pos.le).mpr hR)),
    pair_entire p |y|,pair_nonzero (abs_nonneg y) hR hp',tracks_pair hs A.R hp hm⟩

end Shell

variable {A B : Model} {S : Set ℂ}

/-- Equal endpoint masses place every site of disagreement in the open interval. -/
private lemma interior_of_ne (he : A.SameEnds B) {x : ℝ} (hx : A.p x ≠ B.p x) :
    |x| < A.R := by
  have hle : |x| ≤ A.R := by
    by_cases ha : x ∈ A.S
    · exact A.bound x ha
    by_cases hb : x ∈ B.S
    · exact (B.bound x hb).trans_eq he.1.symm
    exact (hx ((A.outside x ha).trans (B.outside x hb).symm)).elim
  apply hle.lt_of_ne
  intro h
  apply hx
  rcases (abs_eq A.pos.le).mp h with rfl | rfl
  · exact he.2.2.trans (congrArg B.p he.1.symm)
  · exact he.2.1.trans (congrArg (fun y => B.p (-y)) he.1.symm)

theorem diff_shell (hs : IsCompact S) (he : A.SameEnds B) (h : ¬ ∀ x, A.p x = B.p x) :
    ∃ (a : ℝ) (V : TraceRow), 0 < a ∧ EntireRow V ∧ V A.root 0 ≠ 0 ∧
      Tracks S a (A.data-B.data) V := by
  rw [Shell.data_eq (A := A) rfl (Finset.subset_union_left (s₂ := B.S)),
    Shell.data_eq he.1.symm (Finset.subset_union_right (s₁ := A.S)),Shell.blend_sub]
  apply Shell.leading hs
  · intro x hx
    exact sub_eq_zero.mpr ((A.outside x (fun h => hx (Finset.mem_union_left _ h))).trans
      (B.outside x (fun h => hx (Finset.mem_union_right _ h))).symm)
  · simpa only [Pi.sub_apply,sub_ne_zero] using not_forall.mp h
  · exact fun _ hx => interior_of_ne he (sub_ne_zero.mp hx)

private lemma rows_on_union (he : A.SameEnds B) :
    ∃ T : Finset ℝ,
      A.data + A.mirror.data = Shell.blend A.R T (A.p + A.mirror.p) ∧
      B.data + B.mirror.data = Shell.blend A.R T (B.p + B.mirror.p) ∧
      ∀ x, x ∉ T → (A.p + A.mirror.p - (B.p + B.mirror.p)) x = 0 := by
  let T := (A.S ∪ A.mirror.S) ∪ (B.S ∪ B.mirror.S)
  have ha : A.S ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
  have ha' : A.mirror.S ⊆ T := Finset.subset_union_right.trans Finset.subset_union_left
  have hb : B.S ⊆ T := Finset.subset_union_left.trans Finset.subset_union_right
  have hb' : B.mirror.S ⊆ T := Finset.subset_union_right.trans Finset.subset_union_right
  refine ⟨T,?_,?_,fun x hx => ?_⟩
  · rw [Shell.data_eq rfl ha,Shell.data_eq (A := A.mirror) A.mirror_R ha',Shell.blend_add]
  · rw [Shell.data_eq he.1.symm hb,Shell.data_eq (B.mirror_R.trans he.1.symm) hb',Shell.blend_add]
  · simp only [Pi.sub_apply,Pi.add_apply,A.outside x (mt (@ha x) hx),
      A.mirror.outside x (mt (@ha' x) hx),B.outside x (mt (@hb x) hx),
      B.mirror.outside x (mt (@hb' x) hx),add_zero,sub_zero]

theorem even_shell (hs : IsCompact S) (he : A.SameEnds B)
    (h : ¬ ∀ x, A.p x + A.p (-x) = B.p x + B.p (-x)) :
    ∃ (a : ℝ) (V : TraceRow), 0 < a ∧ EntireRow V ∧ V A.root 0 ≠ 0 ∧
      Tracks S a (A.data+A.mirror.data-(B.data+B.mirror.data)) V := by
  obtain ⟨T,ha,hb,hT⟩ := rows_on_union he
  rw [ha,hb,Shell.blend_sub]
  refine Shell.leading hs T hT ?_ ?_
  · simpa only [Pi.sub_apply,Pi.add_apply,mirror_p,sub_ne_zero] using not_forall.mp h
  · intro x hx
    by_cases h₁ : A.p x = B.p x
    · have h₂ : A.p (-x) ≠ B.p (-x) := by
        intro h₂
        exact hx (sub_eq_zero.mpr (congrArg₂ (· + ·) h₁ h₂))
      simpa only [abs_neg] using interior_of_ne he h₂
    · exact interior_of_ne he h₁

theorem even_data (he : A.SameEnds B)
    (h : ∀ x, A.p x + A.p (-x) = B.p x + B.p (-x)) :
    A.data + A.mirror.data = B.data + B.mirror.data := by
  obtain ⟨T,ha,hb,_⟩ := rows_on_union he
  rw [ha,hb,show A.p + A.mirror.p = B.p + B.mirror.p from funext h]

end Model

end Low

end MMSE
