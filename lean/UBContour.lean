import UCNonzero
import UMShift

/-! # Rotation of a Mellin contour through a short angle -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Mellin

open Metric
open Complex (I)
variable {a b c C D x y t r β T : ℝ} {F : ℂ → ℂ}

def dir (β : ℝ) : ℂ := 1 - (β:ℂ)*I

def radial (β x : ℝ) : ℂ := line x (-(β*x))

def bent (F : ℂ → ℂ) (β x : ℝ) : ℂ := F (radial β x) * dir β

def corner (F : ℂ → ℂ) (β x : ℝ) : ℂ := up F x (β*x)

def Along (F : ℂ → ℂ) (β x : ℝ) : Prop :=
  ∃ r : ℝ, |β*x| < r ∧ DifferentiableOn ℂ F (ball (x:ℂ) r)

lemma radial_deriv (β x : ℝ) : HasDerivAt (radial β) (dir β) x := by
  have he : radial β = fun y : ℝ => dir β * (y:ℂ) := by
    ext1 y
    simp only [radial,line,dir,Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  rw [he]
  simpa only [mul_one] using (ofReal_deriv x).const_mul (dir β)

lemma line_dist (x t : ℝ) : dist (line x t) (x:ℂ) = |t| := by
  simp [dist_eq_norm,line]

lemma line_ball (hy : dist (y:ℂ) (x:ℂ) + |β*y| < r)
    (ht : t ∈ uIcc (-(β*y)) 0) : line y t ∈ ball (x:ℂ) r := by
  have ht' : |t| ≤ |β*y| := by
    rcases mem_uIcc.mp ht with h | h
    · rw [abs_of_nonpos h.2, abs_of_nonneg (show 0 ≤ β*y by linarith [h.1,h.2])]
      linarith [h.1]
    · rw [abs_of_nonneg h.1, abs_of_nonpos (show β*y ≤ 0 by linarith [h.1,h.2])]
      exact h.2
  refine (dist_triangle _ (y:ℂ) _).trans_lt ?_
  rw [line_dist]
  linarith

lemma Along.deriv (hF : Along F β x) :
    HasDerivAt (corner F β) (F x - bent F β x) x := by
  obtain ⟨r, hr, hd⟩ := hF
  obtain ⟨G,hG⟩ := hd.isExactOn_ball
  have hx : (x:ℂ) ∈ ball (x:ℂ) r := mem_ball_self ((abs_nonneg _).trans_lt hr)
  have hy : radial β x ∈ ball (x:ℂ) r := by
    rw [mem_ball, radial, line_dist,abs_neg]
    exact hr
  refine ((hG _ hx).comp_ofReal.sub ((hG _ hy).comp x (radial_deriv β x))).congr_of_eventuallyEq ?_
  have hc : Continuous (fun y : ℝ => dist (y:ℂ) (x:ℂ) + |β*y|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (by simpa using hr : dist (x:ℂ) (x:ℂ) + |β*x| < r))] with y hy'
  have hm : MapsTo (line y) (uIcc (-(β*y)) 0) (ball (x:ℂ) r) :=
    fun _ ht => line_ball hy' ht
  change I * (∫ t in -(β*y)..0, F (line y t)) = G y - G (line y (-(β*y)))
  rw [mul_comm]
  erw [← intervalIntegral.integral_mul_const]
  have hi : IntervalIntegrable (F ∘ line y) volume (-(β*y)) 0 := (hd.continuousOn.comp
    (f:=line y) (by unfold line; fun_prop) hm).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (hG _ (hm ht)).comp t (line_deriv y t)) (hi.mul_const I)
  simpa only [Function.comp_apply,line_zero] using he


lemma Along.top (hF : Along F β x) : ContinuousAt (fun y : ℝ => F y) x := by
  obtain ⟨r, hr, hd⟩ := hF
  exact (hd.differentiableAt (ball_mem_nhds _ ((abs_nonneg _).trans_lt hr))).continuousAt.comp
    (f:=Complex.ofReal) (Complex.continuous_ofReal.continuousAt)

lemma Along.bottom (hF : Along F β x) : ContinuousAt (bent F β) x := by
  obtain ⟨r, hr, hd⟩ := hF
  have hy : radial β x ∈ ball (x:ℂ) r := by
    rw [mem_ball, radial, line_dist,abs_neg]
    exact hr
  exact ((hd.differentiableAt (isOpen_ball.mem_nhds hy)).continuousAt.comp
    (radial_deriv β x).continuousAt).mul continuousAt_const

lemma rotate_interval (hab : a ≤ b) (hF : ∀ x ∈ Icc a b, Along F β x) :
    (∫ x : ℝ in a..b, F x) - ∫ x in a..b, bent F β x =
      corner F β b - corner F β a := by
  rw [← uIcc_of_le hab] at hF
  have ht : ContinuousOn (fun x : ℝ => F x) (uIcc a b) :=
    fun x hx => (hF x hx).top.continuousWithinAt
  have hb : ContinuousOn (bent F β) (uIcc a b) :=
    fun x hx => (hF x hx).bottom.continuousWithinAt
  rw [← intervalIntegral.integral_sub ht.intervalIntegrable hb.intervalIntegrable]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => (hF x hx).deriv)
    (ht.sub hb).intervalIntegrable

lemma up_norm (hh : 0 ≤ r) (hF : ∀ t ∈ Icc (-r) 0, ‖F (line x t)‖ ≤ C) :
    ‖up F x r‖ ≤ C * r := by
  rw [up,norm_mul,Complex.norm_I,one_mul]
  have hb : ∀ t ∈ uIoc (-r) 0, ‖F (line x t)‖ ≤ C := by
    rw [uIoc_of_le (neg_nonpos.mpr hh)]
    exact fun t ht => hF t (Ioc_subset_Icc_self ht)
  simpa only [zero_sub,neg_neg,abs_of_nonneg hh] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb


theorem rotate_low (hT : 0 < T) (hβ : 0 ≤ β) (hD : 0 ≤ D)
    (hF : ∀ x ∈ Ioc 0 T, Along F β x)
    (hb : ∀ x ∈ Ioc 0 T, ∀ t ∈ Icc (-(β*x)) 0, ‖F (line x t)‖ ≤ C)
    (hd : ∀ x ∈ Ioc 0 T, ‖bent F β x‖ ≤ D) :
    IntegrableOn (fun x : ℝ => F x) (Ioc 0 T) ∧
     ‖(∫ x : ℝ in Ioc 0 T, F x) - corner F β T‖ ≤ D*T := by
  have hr (x : ℝ) (hx : x ∈ Ioc 0 T) : ‖F x‖ ≤ C := by
    simpa only [line_zero] using hb x hx 0
      ⟨neg_nonpos.mpr (mul_nonneg hβ hx.1.le),le_rfl⟩
  have hc : ContinuousOn (fun x : ℝ => F x) (Ioc 0 T) :=
    fun x hx => (hF x hx).top.continuousWithinAt
  have hi : IntegrableOn (fun x : ℝ => F x) (Ioc 0 T) :=
    (integrableOn_const (C:=C) measure_Ioc_lt_top.ne).mono'
      (hc.aestronglyMeasurable measurableSet_Ioc) ((ae_restrict_mem measurableSet_Ioc).mono hr)
  refine ⟨hi, ?_⟩
  have hc' : Continuous (fun a : ℝ => C*a + D*T + C*(β*a)) := by fun_prop
  have hl : Tendsto (fun a : ℝ => C*a + D*T + C*(β*a)) (𝓝[>] 0) (𝓝 (D*T)) := by
    simpa only [mul_zero,zero_add,add_zero] using
      (hc'.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)]
    with a ha haT
  change 0 < a at ha
  change a < T at haT
  have hi₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
    (hi.mono_set (Ioc_subset_Ioc_right haT.le))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le haT.le).mpr
    (hi.mono_set (Ioc_subset_Ioc_left ha.le))

  have he := rotate_interval haT.le (F:=F) (β:=β)
    (fun x hx => hF x ⟨ha.trans_le hx.1,hx.2⟩)
  have he' : (∫ x : ℝ in Ioc 0 T, F x) - corner F β T =
      (∫ x : ℝ in 0..a, F x) + (∫ x in a..T, bent F β x) - corner F β a := by
    rw [← intervalIntegral.integral_of_le hT.le,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    linear_combination he
  have hi₃ : ‖∫ x : ℝ in 0..a, F x‖ ≤ C*a := by
    simpa only [sub_zero,abs_of_pos ha] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f:=fun x : ℝ => F x) (a:=0) (b:=a) (C:=C)
        (by rw [uIoc_of_le ha.le]; exact fun x hx => hr x ⟨hx.1,hx.2.trans haT.le⟩)
  have hi₄ : ‖∫ x in a..T, bent F β x‖ ≤ D*T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=D) ?_).trans
      (mul_le_mul_of_nonneg_left ?_ hD)
    · rw [uIoc_of_le haT.le]
      exact fun x hx => hd x ⟨ha.trans hx.1,hx.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr haT.le)]
      linarith
  rw [he']
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hi₃ hi₄))
    (up_norm (mul_nonneg hβ ha.le) (hb a ⟨ha,haT.le⟩)))


theorem rotate_high (hT : 0 ≤ T) (hβ : 0 ≤ β) (hc : c < 0) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : ∀ x : ℝ, T ≤ x → Along F β x)
    (hb : ∀ x : ℝ, T ≤ x → ∀ t ∈ Icc (-(β*x)) 0, ‖F (line x t)‖ ≤ C * Real.exp (c*x))
    (hd : ∀ x : ℝ, T ≤ x → ‖bent F β x‖ ≤ D * Real.exp (c*x)) :
    IntegrableOn (fun x : ℝ => F x) (Ioi T) ∧ ‖upper F T (β*T)‖ ≤ D / -c := by
  have hr (x : ℝ) (hx : T ≤ x) : ‖F x‖ ≤ C * Real.exp (c*x) := by
    simpa only [line_zero] using hb x hx 0
      ⟨neg_nonpos.mpr (mul_nonneg hβ (hT.trans hx)),le_rfl⟩
  have hi := (ray_int hT hc hC (f:=fun x : ℝ => F x)
    (fun x hx => (hF x (le_of_lt hx)).top.continuousWithinAt) hr).1
  obtain ⟨hj, hm⟩ := ray_int hT hc hD (f:=bent F β)
    (fun x hx => (hF x (le_of_lt hx)).bottom.continuousWithinAt) hd
  have hl : Tendsto (corner F β) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x * Real.exp (c*x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,neg_neg] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-c) (neg_pos.mpr hc)

    have ht' : Tendsto (fun x : ℝ => C*β*(x*Real.exp (c*x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (C*β)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht'
    filter_upwards [eventually_ge_atTop T] with x hx
    exact (up_norm (mul_nonneg hβ (hT.trans hx)) (hb x hx)).trans_eq (by ring)
  have he : upper F T (β*T) = ∫ x : ℝ in Ioi T, bent F β x := by
    have h₁ := (intervalIntegral_tendsto_integral_Ioi T hi tendsto_id).const_add (corner F β T)
    have h₂ := (intervalIntegral_tendsto_integral_Ioi T hj tendsto_id).add hl
    rw [add_zero] at h₂
    apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    filter_upwards [eventually_ge_atTop T] with b hb'
    simp only [id_eq]
    linear_combination rotate_interval hb' (F:=F) (β:=β) (fun x hx => hF x hx.1)
  exact ⟨hi,he.symm ▸ hm⟩

end Mellin

end Inverse

end MMSE
