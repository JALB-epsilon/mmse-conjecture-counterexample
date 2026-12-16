import UJSetup
import UMRect

/-! # Adaptive rectangles and positive exponential quadrature -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line line_re line_im line_zero)

structure Rule (L : ℝ) (n : ℕ) where
  t : Fin n → ℝ
  w : Fin n → ℝ
  size : (n:ℝ) ≤ Real.exp (L/2000)
  range : ∀ i, t i ∈ Icc 0 (L/10)
  pos : ∀ i, 0 ≤ w i
  total : (∑ i, w i) = L/10
  approx : ∀ c : ℂ, ‖c‖ ≤ 10^7*L^2 →
    ‖(∫ v : ℝ in 0..(L/10), Complex.exp (c*v)) -
      ∑ i, (w i : ℂ)*Complex.exp (c*t i)‖ ≤ Real.exp (-10000*L)

variable {L j r ω x y : ℝ} {f : ℂ → ℂ}

lemma get_rule (hq : LocalQuadrature L) : ∃ n : ℕ, Nonempty (Rule L n) := by
  obtain ⟨n,t,w,hn,ht,hw,hs,ha⟩ := hq
  exact ⟨n,⟨t,w,hn,ht,hw,hs,ha⟩⟩

/-- The rectangle can contract by two units to separate its vertical sides from ω. -/
structure Cut (j ω r : ℝ) : Prop where
  lo : 199998 ≤ r
  hi : r ≤ 200000
  gap : |ω-j| ≤ r-1 ∨ r+1 ≤ |ω-j|

lemma get_cut (j ω : ℝ) : ∃ r : ℝ, Cut j ω r := by
  rcases le_total |ω-j| 199999 with h|h
  · exact ⟨200000,by norm_num,le_rfl,Or.inl (by linarith)⟩
  · exact ⟨199998,le_rfl,by norm_num,Or.inr (by linarith)⟩

def target (f : ℂ → ℂ) (j r ω : ℝ) := if |ω-j| ≤ r then f ω else 0

lemma Cut.pos (h : Cut j ω r) : 0 < r := by linarith [h.lo]

lemma Cut.left (h : Cut j ω r) : |(j-r)-j| = r := by
  rw [show (j-r)-j = -r by ring,abs_neg,abs_of_pos h.pos]

lemma Cut.right (h : Cut j ω r) : |(j+r)-j| = r := by
  rw [add_sub_cancel_left,abs_of_pos h.pos]

lemma Cut.dist (h : Cut j ω r) (hx : |x-j| = r) : 1 ≤ |x-ω| := by
  rcases h.gap with hi|ho
  · linarith [abs_sub_le x ω j]
  · linarith [abs_sub_le ω x j,abs_sub_comm x ω]

lemma Cut.target_error (h : Cut j ω r) (hf : LocalHyp L j f) :
    ‖target f j 200000 ω - target f j r ω‖ ≤ Real.exp (-4100*L) := by
  by_cases hi : |ω-j| ≤ r
  · rw [target,target,if_pos (hi.trans h.hi),if_pos hi,sub_self,norm_zero]
    exact Real.exp_nonneg _
  rw [target,target,if_neg hi,sub_zero]
  split_ifs with hu
  · exact hf.edge ω hu (by norm_num) (by rw [Complex.ofReal_re]; linarith [h.lo])
  rw [norm_zero]; exact Real.exp_nonneg _

lemma Cut.x_bound (h : Cut j ω r) (hx : x ∈ Icc (j-r) (j+r)) : |x-j| ≤ 200000 :=
  abs_le.mpr ⟨by linarith [h.hi,hx.1],by linarith [h.hi,hx.2]⟩

lemma Cut.inside (h : Cut j ω r) (hi : |ω-j| ≤ r) : j-r < ω ∧ ω < j+r := by
  have hs : |ω-j| ≤ r-1 := h.gap.resolve_right (by linarith)
  constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]

lemma Cut.edge_norm (h : Cut j ω r) (hf : LocalHyp L j f) (hx : |x-j| = r)
    (hy : |y| ≤ 100000) : ‖f (line x y)‖ ≤ Real.exp (-4100*L) :=
  hf.edge _ (by rw [line_re,hx]; exact h.hi) (by rwa [line_im]) (by rw [line_re,hx]; exact h.lo)

lemma z_norm (hL : 1 ≤ L) (hf : LocalHyp L j f)
    (hx : |x-j| ≤ 200000) (hy : |y| ≤ 100000) (hw : |ω| ≤ 4000000*L^2) :
    ‖line x y - ω‖ ≤ 10^7*L^2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hz := Complex.norm_le_abs_re_add_abs_im (line x y)
  rw [line_re,line_im] at hz
  have hx' : |x| ≤ |x-j| + |j| := by simpa only [sub_zero] using abs_sub_le x j 0
  nlinarith [hf.center]

end MMSE.Inverse.Local
