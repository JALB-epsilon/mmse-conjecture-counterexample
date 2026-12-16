import UJMove

/-! # Uniform approximation error over the frequency interval -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)

variable {j r ω L σ : ℝ} {f : ℂ → ℂ} {n : ℕ}

def Rule.mid (q : Rule L n) (f : ℂ → ℂ) (j σ ω : ℝ) :=
  hor (q.shifted f σ ω) (j-200000) (j+200000) 0

def sideCost (L : ℝ) := 800000*Real.exp (-6700*L) + 200000*edgeCost L + 4*edgeCost L

lemma Rule.upper (q : Rule L n) (hL : 1 ≤ L)
    (h : Cut j ω r) (hf : LocalHyp L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖hor (cauchy f ω) (j-r) (j+r) 100000 - q.mid f j 1 ω‖ ≤ sideCost L := by
  have he := q.horizontal_error hL h hf hw (σ:=1) (y:=100000)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Complex.ofReal_one,one_mul] at he
  have hm := q.move h hf (σ:=1) (l:=0) (u:=100000) (by norm_num) (by norm_num)
    (fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2) (fun y hy => by rw [one_mul]; exact hy.1)
  rw [sideCost,add_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hm (q.extend hL h hf 1))))

lemma Rule.lower (q : Rule L n) (hL : 1 ≤ L)
    (h : Cut j ω r) (hf : LocalHyp L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖-hor (cauchy f ω) (j-r) (j+r) (-100000) - q.mid f j (-1) ω‖ ≤ sideCost L := by
  have he := q.horizontal_error hL h hf hw (σ:=-1) (y:=-100000)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,
    show ∀ a b : ℂ, a - -b = -(-a-b) by intros; ring,norm_neg] at he
  have hm := q.move h hf (σ:=-1) (l:=-100000) (u:=0) (by norm_num) (by norm_num)
    (fun y hy => by rw [abs_of_nonpos hy.2]; linarith [hy.1]) (fun y hy => by linarith [hy.2])
  rw [norm_sub_rev] at hm
  rw [sideCost,add_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hm (q.extend hL h hf (-1)))))

lemma Rule.inner_error (q : Rule L n) (hL : 1 ≤ L)
    (h : Cut j ω r) (hf : LocalHyp L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖2*π*target f j r ω - (q.mid f j 1 ω + q.mid f j (-1) ω)‖ ≤
      400000*Real.exp (-4100*L) + 2*sideCost L := by
  rw [← h.loop_target hf,loop]
  rw [show ∀ a b c d e g : ℂ, a+b-c-d-(e+g) = (a-d)+((b-e)+(-c-g)) by intros; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans ((add_le_add (h.vertical_bound hf h.left)
      (h.vertical_bound hf h.right)).trans_eq ?_)
    ring
  · rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (q.upper hL h hf hw) (q.lower hL h hf hw))

def normalizer : ℂ := (2*π)⁻¹

lemma norm_normalizer : ‖normalizer‖ ≤ 1 := by
  rw [normalizer,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

lemma normalize_bound (a b : ℂ) : ‖a - normalizer*b‖ ≤ ‖2*π*a - b‖ := by
  have hn : (2:ℂ)*π ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have he : a-normalizer*b = normalizer*(2*π*a-b) := by
    rw [mul_sub,← mul_assoc normalizer,normalizer,inv_mul_cancel₀ hn,one_mul]
  rw [he,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) norm_normalizer

lemma Rule.target_bound (q : Rule L n) (hL : 1 ≤ L)
    (hf : LocalHyp L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖target f j 200000 ω - normalizer*(q.mid f j 1 ω + q.mid f j (-1) ω)‖ ≤
      Real.exp (-4100*L) + (400000*Real.exp (-4100*L) + 2*sideCost L) := by
  obtain ⟨r,h⟩ := get_cut j ω
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h.target_error hf)
    ((normalize_bound _ _).trans (q.inner_error hL h hf hw)))

end MMSE.Inverse.Local
