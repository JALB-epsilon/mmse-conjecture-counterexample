import UJBox

/-! # Horizontal and vertical integrals on translated rectangles -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line line_re line_im line_zero)

def hor (F : ℂ → ℂ) (a b y : ℝ) := ∫ x in a..b, F (line x y)

def vert (F : ℂ → ℂ) (x l u : ℝ) := I * ∫ y in l..u, F (line x y)

def loop (F : ℂ → ℂ) (a b l u : ℝ) :=
  vert F a l u + hor F a b u - hor F a b l - vert F b l u

def raiseBy (u : ℝ) (z : ℂ) := z + u * I

variable {a b l u x y C : ℝ} {F G : ℂ → ℂ}

lemma raise_line (u x y : ℝ) : raiseBy u (line x y) = line x (y+u) := by
  unfold raiseBy line
  push_cast
  ring

lemma raise_re (u : ℝ) (z : ℂ) : (raiseBy u z).re = z.re := by simp [raiseBy]
lemma raise_im (u : ℝ) (z : ℂ) : (raiseBy u z).im = z.im + u := by simp [raiseBy]

lemma vert_up (F : ℂ → ℂ) (x l u : ℝ) :
    vert F x l u = Mellin.up (F ∘ raiseBy u) x (u-l) := by
  simp only [vert,Mellin.up,Function.comp_apply,raise_line]
  rw [intervalIntegral.integral_comp_add_right (fun t => F (line x t)),
    show -(u-l)+u = l by ring,zero_add]

lemma loop_eq (F : ℂ → ℂ) (a b l u : ℝ) :
    loop F a b l u = Mellin.loop (F ∘ raiseBy u) a b (u-l) := by
  simp only [loop,Mellin.loop,vert_up,hor,Function.comp_apply,raise_line,zero_add,
    show -(u-l)+u = l by ring]

lemma raised_mem {z : ℂ} (hz : z ∈ Mellin.rect a b (u-l)) :
    (raiseBy u z).re ∈ Icc a b ∧ (raiseBy u z).im ∈ Icc l u := by
  rw [raise_re,raise_im]
  exact ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩

lemma loop_zero (hab : a ≤ b) (hlu : l ≤ u)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc l u → DifferentiableAt ℂ F z) :
    loop F a b l u = 0 := by
  rw [loop_eq]
  refine Mellin.loop_zero hab (sub_nonneg.mpr hlu) fun z hz => ?_
  have hm := raised_mem hz
  exact ((hd _ hm.1 hm.2).comp z
    (show DifferentiableAt ℂ (raiseBy u) z by unfold raiseBy; fun_prop)).differentiableWithinAt

lemma hor_norm (hab : a ≤ b) (h : ∀ x ∈ Icc a b, ‖F (line x y)‖ ≤ C) :
    ‖hor F a b y‖ ≤ C * (b-a) := by
  unfold hor
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  rw [uIoc_of_le hab]
  exact fun _ hx => h _ (Ioc_subset_Icc_self hx)

lemma vert_norm (hlu : l ≤ u) (h : ∀ y ∈ Icc l u, ‖F (line x y)‖ ≤ C) :
    ‖vert F x l u‖ ≤ C * (u-l) := by
  rw [vert,norm_mul,Complex.norm_I,one_mul,← abs_of_nonneg (sub_nonneg.mpr hlu)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  rw [uIoc_of_le hlu]
  exact fun _ hy => h _ (Ioc_subset_Icc_self hy)

lemma hor_int (hab : a ≤ b) (hc : ∀ x ∈ Icc a b, ContinuousAt F (line x y)) :
    IntervalIntegrable (fun x => F (line x y)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro x hx
  exact ((hc x hx).comp (f:=fun x => line x y) (by unfold line; fun_prop)).continuousWithinAt

lemma hor_diff {c : ℂ} (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, ContinuousAt F (line x y))
    (hg : ∀ x ∈ Icc a b, ContinuousAt G (line x y))
    (h : ∀ x ∈ Icc a b, ‖F (line x y) - c * G (line x y)‖ ≤ C) :
    ‖hor F a b y - c * hor G a b y‖ ≤ C * (b-a) := by
  unfold hor
  erw [← intervalIntegral.integral_const_mul]
  erw [← intervalIntegral.integral_sub (hor_int hab hf) ((hor_int hab hg).const_mul c)]
  exact hor_norm (F:=fun z => F z - c*G z) hab h

lemma horizontal_move (hab : a ≤ b) (hlu : l ≤ u)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc l u → DifferentiableAt ℂ F z)
    (ha : ∀ y ∈ Icc l u, ‖F (line a y)‖ ≤ C) (hb : ∀ y ∈ Icc l u, ‖F (line b y)‖ ≤ C) :
    ‖hor F a b u - hor F a b l‖ ≤ 2 * (C * (u-l)) := by
  have he := loop_zero hab hlu hd
  unfold loop at he
  rw [show hor F a b u - hor F a b l = vert F b l u - vert F a l u by linear_combination he]
  exact (norm_sub_le _ _).trans ((add_le_add (vert_norm hlu hb) (vert_norm hlu ha)).trans_eq
    (two_mul _).symm)

end MMSE.Inverse.Local
