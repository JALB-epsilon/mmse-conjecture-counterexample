import UJPath

/-! # Cauchy integral on the adaptive rectangle -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line line_re line_im line_zero)

variable {j r ω L a b x y : ℝ} {f : ℂ → ℂ}

def cauchy (f : ℂ → ℂ) (ω : ℝ) (z : ℂ) := I * f z / (z-ω)

lemma cauchy_diff {z : ℂ} (hf : DifferentiableAt ℂ f z) (hz : z-ω ≠ 0) :
    DifferentiableAt ℂ (cauchy f ω) z :=
  (hf.const_mul I).div ((hasDerivAt_id' z).differentiableAt.sub_const _) hz

lemma pole_loop (ha : a < ω) (hb : ω < b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ 100000 → DifferentiableAt ℂ f z) :
    loop (cauchy f ω) a b (-100000) 100000 = 2*π*f ω := by
  let p := line ω (-100000)
  let F := fun z => I * f (raiseBy 100000 z)
  let G := fun z => z-p
  have hx : a < p.re := by unfold p; rw [line_re]; exact ha
  have hx' : p.re < b := by unfold p; rw [line_re]; exact hb
  have hy : -((100000:ℝ) - -100000) < p.im := by unfold p; rw [line_im]; norm_num
  have hy' : p.im < 0 := by unfold p; rw [line_im]; norm_num
  have hF : DifferentiableOn ℂ F (Mellin.rect a b (100000 - -100000)) := by
    intro z hz
    have hm := raised_mem (u:=100000) (l:=-100000) hz
    exact (((hd _ hm.1 (abs_le.mpr hm.2)).comp z
      (show DifferentiableAt ℂ (raiseBy 100000) z by unfold raiseBy; fun_prop)).const_mul I
      ).differentiableWithinAt
  have hG : DifferentiableOn ℂ G (Mellin.rect a b (100000 - -100000)) := by unfold G; fun_prop
  have hg : deriv G p = 1 := ((hasDerivAt_id' p).sub_const p).deriv
  have he := Mellin.loop_residue hx hx' hy hy' hF hG (sub_self _)
    (by rw [hg]; norm_num) (fun _ _ h => sub_ne_zero.mpr h)
  have hp : raiseBy 100000 p = ω := by rw [show p = line ω (-100000) from rfl,
    raise_line,neg_add_cancel,line_zero]
  have heq : cauchy f ω ∘ raiseBy 100000 = fun z => F z / G z := by
    funext z
    simp only [Function.comp_apply,cauchy,F,G,p,raiseBy,line,Complex.ofReal_neg]
    congr 1
    push_cast
    ring
  rw [loop_eq,heq,he,hg,div_one]
  unfold F
  rw [hp]
  linear_combination (-2*π*f ω) * Complex.I_sq

lemma Cut.loop_target (h : Cut j ω r) (hf : LocalHyp L j f) :
    loop (cauchy f ω) (j-r) (j+r) (-100000) 100000 = 2*π*target f j r ω := by
  unfold target
  split_ifs with hi
  · exact pole_loop (h.inside hi).1 (h.inside hi).2 fun z hx hy =>
      (hf.analytic _ (h.x_bound hx) hy).differentiableAt
  rw [mul_zero]
  refine loop_zero (by linarith [h.pos]) (by norm_num) fun z hx hy => ?_
  refine cauchy_diff (hf.analytic _ (h.x_bound hx) (abs_le.mpr hy)).differentiableAt
    (sub_ne_zero.mpr ?_)
  intro he
  rw [he,Complex.ofReal_re] at hx
  exact hi (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)

lemma horizontal_denom (hy : |y| = 100000) (x ω : ℝ) : 1 ≤ ‖line x y - ω‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,line_im,Complex.ofReal_im,sub_zero,hy]
  norm_num

lemma Cut.vertical_bound (h : Cut j ω r) (hf : LocalHyp L j f)
    (hx : |x-j| = r) :
    ‖vert (cauchy f ω) x (-100000) 100000‖ ≤ 200000 * Real.exp (-4100*L) := by
  have h₁ : 200000 * Real.exp (-4100*L) =
      Real.exp (-4100*L) * (100000 - -100000) := by ring
  rw [h₁]
  apply vert_norm (by norm_num)
  intro y hy
  rw [cauchy,norm_div,norm_mul,Complex.norm_I,one_mul]
  have hd : 1 ≤ ‖line x y - ω‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re,line_re,Complex.ofReal_re]; exact h.dist hx
  exact (div_le_self (norm_nonneg _) hd).trans (h.edge_norm hf hx (abs_le.mpr hy))

end MMSE.Inverse.Local
