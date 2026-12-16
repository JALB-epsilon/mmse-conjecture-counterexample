import UJExpo

/-! # Moving the exponential integrals to the real axis -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line line_re line_im line_zero)

variable {j r ω L x y σ a b l u : ℝ} {f : ℂ → ℂ} {n : ℕ}

lemma Rule.horizontal_error (q : Rule L n) (hL : 1 ≤ L)
    (h : Cut j ω r) (hf : LocalHyp L j f) (hw : |ω| ≤ 4000000*L^2)
    (hs : |σ| = 1) (hy : |y| = 100000) (ht : σ*y = 100000) :
    ‖hor (cauchy f ω) (j-r) (j+r) y - σ * hor (q.shifted f σ ω) (j-r) (j+r) y‖ ≤
      800000 * Real.exp (-6700*L) := by
  have hd (x : ℝ) (hx : x ∈ Icc (j-r) (j+r)) : DifferentiableAt ℂ f (line x y) :=
    (hf.analytic _ (by rw [line_re]; exact h.x_bound hx) (by rw [line_im]; exact hy.le)).differentiableAt
  refine (hor_diff (C:=Real.exp (3300*L) * (2*Real.exp (-10000*L)))
    (by linarith [h.pos]) (fun x hx => (cauchy_diff (hd x hx)
      (norm_pos_iff.mp (one_pos.trans_le (horizontal_denom hy x ω)))).continuousAt)
    (fun x hx => (q.shifted_diff (hd x hx) _ _).continuousAt) ?_).trans ?_
  rotate_left
  · have he : Real.exp (3300*L) * (2*Real.exp (-10000*L)) = 2 * Real.exp (-6700*L) := by
      rw [mul_left_comm,← Real.exp_add,show 3300*L + -10000*L = -6700*L by ring]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right h.hi (Real.exp_nonneg (-6700*L))]
  intro x hx
  have hb := hf.rect (line x y) (by rw [line_re]; exact h.x_bound hx)
    (by rw [line_im]; exact hy.le)
  have hp := q.pole_error hs (z:=line x y) (by rwa [line_im]) (horizontal_denom hy x ω)
    (z_norm hL hf (h.x_bound hx) hy.le hw)
  rw [cauchy,Rule.shifted,show I * f (line x y) / (line x y-ω) -
      σ * (f (line x y) * q.kernel (freq σ ω (line x y))) =
    f (line x y) * (I/(line x y-ω) - σ*q.kernel (freq σ ω (line x y))) by ring,norm_mul]
  exact mul_le_mul hb hp (norm_nonneg _) (Real.exp_nonneg _)

def edgeCost (L : ℝ) := Real.exp (-4100*L) * (L/10)

lemma Rule.move (q : Rule L n) (h : Cut j ω r) (hf : LocalHyp L j f)
    (hlu : l ≤ u) (hv : u-l = 100000)
    (hy : ∀ y ∈ Icc l u, |y| ≤ 100000) (ht : ∀ y ∈ Icc l u, 0 ≤ σ*y) :
    ‖hor (q.shifted f σ ω) (j-r) (j+r) u - hor (q.shifted f σ ω) (j-r) (j+r) l‖ ≤
      200000 * edgeCost L := by
  have hd (z : ℂ) (hx : z.re ∈ Icc (j-r) (j+r)) (hz : z.im ∈ Icc l u) :
      DifferentiableAt ℂ (q.shifted f σ ω) z :=
    q.shifted_diff (hf.analytic z (h.x_bound hx) (hy _ hz)).differentiableAt _ _
  refine (horizontal_move (by linarith [h.pos]) hlu hd
    (fun t h' => q.shifted_edge h hf h.left (hy t h') (ht t h'))
    (fun t h' => q.shifted_edge h hf h.right (hy t h') (ht t h'))).trans_eq ?_
  rw [hv,edgeCost]
  ring

lemma Rule.real_int (q : Rule L n) (hf : LocalHyp L j f) (σ ω : ℝ)
    (ha : j-200000 ≤ a) (hab : a ≤ b) (hb : b ≤ j+200000) :
    IntervalIntegrable (fun x => q.shifted f σ ω (line x 0)) volume a b := by
  refine hor_int hab fun x hx => (q.shifted_diff
    (hf.analytic _ ?_ ?_).differentiableAt _ _).continuousAt
  · rw [line_re]
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · rw [line_im]; norm_num

lemma Rule.real_edge (q : Rule L n) (hf : LocalHyp L j f) (σ ω : ℝ)
    (hab : a ≤ b) (hc : ∀ x ∈ Icc a b, |x-j| ≤ 200000 ∧ 199998 ≤ |x-j|) :
    ‖hor (q.shifted f σ ω) a b 0‖ ≤ edgeCost L * (b-a) := by
  apply hor_norm hab
  intro x hx
  have he := hf.edge (line x 0) (by rw [line_re]; exact (hc x hx).1)
    (by rw [line_im]; norm_num) (by rw [line_re]; exact (hc x hx).2)
  rw [Rule.shifted,norm_mul]
  exact mul_le_mul he (q.kernel_norm (by rw [line_im,mul_zero]) _) (norm_nonneg _)
    (Real.exp_nonneg _)

lemma Rule.extend (q : Rule L n) (hL : 1 ≤ L) (h : Cut j ω r) (hf : LocalHyp L j f) (σ : ℝ) :
    ‖hor (q.shifted f σ ω) (j-r) (j+r) 0 - hor (q.shifted f σ ω) (j-200000) (j+200000) 0‖ ≤
      4 * edgeCost L := by
  have ha : j-200000 ≤ j-r := by linarith [h.hi]
  have hb : j-r ≤ j+r := by linarith [h.pos]
  have hc : j+r ≤ j+200000 := by linarith [h.hi]
  have hl := q.real_int hf σ ω le_rfl ha (hb.trans hc)
  have hm := q.real_int hf σ ω ha hb hc
  have hr := q.real_int hf σ ω (ha.trans hb) hc le_rfl
  have h₁ := q.real_edge hf σ ω ha (by
    intro x hx
    rw [abs_of_nonpos (by linarith [hx.2,h.pos] : x-j ≤ 0)]
    constructor <;> linarith [hx.1,hx.2,h.lo])
  have h₂ := q.real_edge hf σ ω hc (by
    intro x hx
    rw [abs_of_nonneg (by linarith [hx.1,h.pos] : 0 ≤ x-j)]
    constructor <;> linarith [hx.1,hx.2,h.lo])
  unfold hor at *
  rw [← intervalIntegral.integral_add_adjacent_intervals (hl.trans hm) hr,
    ← intervalIntegral.integral_add_adjacent_intervals hl hm,
    show ∀ a b c : ℂ, b-(a+b+c) = -(a+c) by intros; ring,norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have he : 0 ≤ edgeCost L := mul_nonneg (Real.exp_nonneg _) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h.lo he]

end MMSE.Inverse.Local
