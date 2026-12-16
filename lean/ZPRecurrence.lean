import ZPCoeff

/-! # Gaussian primitives and the residual recursion -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Primitive

/-- The divided difference removes the constant term of the numerator at zero.
The condition `Regular F n` makes this term vanish. -/
def prim (F : ℂ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | n+1 => dslope (fun z => deriv (prim F n) z - layer F n z) 0

def residual (F : ℂ → ℂ → ℂ) (n : ℕ) (s z : ℂ) : ℂ :=
  tail F n s z - deriv (prim F n) z

def Regular (F : ℂ → ℂ → ℂ) (n : ℕ) : Prop := deriv (prim F n) 0 = layer F n 0

structure Region (F : ℂ → ℂ → ℂ) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  zero : (0:ℂ) ∈ U
  analytic : ∀ z ∈ U, AnalyticAt ℂ (Function.uncurry F) (0,z)

variable {F : ℂ → ℂ → ℂ} {U V : Set ℂ} {d C : ℝ} {z s : ℂ} {n : ℕ}

lemma Region.disk {w : ℂ} (H : Region F U) (hw : w ∈ U) :
    ∃ d > 0, d ≤ 1 ∧ closedBall w d ⊆ U ∧ ∃ C > 0, Disk F (closedBall w d) d C := by
  obtain ⟨a,ha,C,hC,h⟩ := local_disk (H.analytic w hw)
  obtain ⟨b,hb,hU⟩ := nhds_basis_closedBall.mem_iff.mp (H.isOpen.mem_nhds hw)
  let d := min (min a b) 1
  have hda : d ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hdb : d ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  exact ⟨d,lt_min (lt_min ha hb) one_pos,min_le_right _ _,
    (closedBall_subset_closedBall hdb).trans hU,C,hC,fun z hz s hs =>
      h z (closedBall_subset_closedBall hda hz) s (closedBall_subset_closedBall hda hs)⟩

lemma Region.prim_diff (H : Region F U) (n : ℕ) : DifferentiableOn ℂ (prim F n) U := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    rw [prim, Complex.differentiableOn_dslope (H.isOpen.mem_nhds H.zero)]
    exact (ih.deriv H.isOpen).sub (fun w hw =>
      (layer_analytic (H.analytic w hw) n).differentiableAt.differentiableWithinAt)

lemma Region.prim_analytic (H : Region F U) (hz : z ∈ U) (n : ℕ) :
    AnalyticAt ℂ (prim F n) z :=
  (H.prim_diff n).analyticAt (H.isOpen.mem_nhds hz)

lemma prim_odd (he : ∀ s z, F s (-z) = F s z) (n : ℕ) (z : ℂ) :
    prim F n (-z) = -prim F n z := by
  induction n generalizing z with
  | zero => simp [prim]
  | succ n ih =>
    let f := fun w => deriv (prim F n) w - layer F n w
    have hev (w : ℂ) : f (-w) = f w := by
      have h := deriv_comp_neg (prim F n) w
      simp only [ih, deriv.fun_neg, neg_inj] at h
      exact congrArg₂ (· - ·) h.symm (layer_even he n w)
    change dslope f 0 (-z) = - dslope f 0 z
    by_cases hz : z = 0
    · have h := deriv_comp_neg f 0
      simp only [hev, neg_zero] at h
      simpa [hz, dslope_same] using h
    · apply mul_left_cancel₀ hz
      have h₁ := sub_smul_dslope f 0 (-z)
      have h₂ := sub_smul_dslope f 0 z
      simp only [sub_zero, smul_eq_mul, hev, neg_mul] at h₁ h₂
      rw [mul_neg, h₂, ← h₁, neg_neg]

lemma prim_zero (he : ∀ s z, F s (-z) = F s z) (n : ℕ) : prim F n 0 = 0 := by
  simpa only [neg_zero, neg_eq_self] using (prim_odd he n 0).symm

lemma Regular.deriv_eq (h : Regular F n) (z : ℂ) :
    deriv (prim F n) z = layer F n z + z * prim F (n+1) z := by
  have e := sub_smul_dslope (fun w => deriv (prim F n) w - layer F n w) 0 z
  simp only [sub_zero, smul_eq_mul, show deriv (prim F n) 0 = layer F n 0 from h,
    sub_self] at e
  rw [prim, e]
  ring

lemma gauss_diff (s z : ℂ) : HasDerivAt (gauss s) (gauss s z * (-z / s)) z := by
  have h := ((((hasDerivAt_id' z).fun_pow 2).neg).div_const (2*s)).cexp
  convert h using 1
  unfold gauss
  simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma gauss_cont (s : ℂ) : Continuous (gauss s) :=
  continuous_iff_continuousAt.mpr (fun z => (gauss_diff s z).continuousAt)

lemma Disk.residual_zero (h : Disk F V d C) (hd : 0 < d)
    (hs : ‖s‖ ≤ d/2) (hz : z ∈ V) : residual F 0 s z = F s z := by
  simp [residual, h.tail_zero hd hs hz, prim]

lemma Disk.regular_iff (h : Disk F V d C) (hd : 0 < d) (hC : 0 < C)
    (hz : (0:ℂ) ∈ V) (n : ℕ) : Regular F n ↔ residual F n 0 0 = 0 := by
  rw [residual, h.tail_eq hd hC (s := 0) (by simp; positivity) hz n,
    zero_mul, add_zero, sub_eq_zero]
  exact eq_comm

lemma Disk.residual_cont (h : Disk F V d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hV : V ⊆ U) (n : ℕ) :
    ContinuousOn (Function.uncurry (residual F n)) (closedBall (0:ℂ) (d/2) ×ˢ V) :=
  (h.tail_cont hd hC n).sub (g := fun p : ℂ × ℂ => deriv (prim F n) p.2)
    (fun _ hp => ((H.prim_analytic (hV hp.2) n).deriv.continuousAt.comp
      continuousAt_snd).continuousWithinAt)

lemma Disk.residual_cont_z (h : Disk F V d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hV : V ⊆ U) (hs : ‖s‖ ≤ d/2) (n : ℕ) :
    ContinuousOn (residual F n s) V :=
  (h.residual_cont hd hC H hV n).comp (f := fun z => (s,z))
    (continuousOn_const.prodMk continuousOn_id)
    (fun _ hz => ⟨mem_closedBall_zero_iff.mpr hs,hz⟩)

/-- With the constant obstruction removed, the residuals differ by a total derivative. -/
lemma Disk.deriv_step (h : Disk F V d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hV : V ⊆ U) (hs : ‖s‖ ≤ d/2) (hs' : s ≠ 0)
    (hr : Regular F n) (hz : z ∈ V) :
    HasDerivAt (fun w => gauss s w * prim F (n+1) w)
      (gauss s z * residual F n s z / s - gauss s z * residual F (n+1) s z) z := by
  have hP := (H.prim_analytic (hV hz) (n+1)).differentiableAt.hasDerivAt
  convert (gauss_diff s z).fun_mul hP using 1
  rw [residual, residual, h.tail_eq hd hC hs hz n, hr.deriv_eq]
  field_simp
  ring

end Primitive

end Low

end MMSE
