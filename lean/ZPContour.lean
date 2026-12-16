import ZPFlat
import ZPPropagation

/-! # Gaussian contour periods of flat analytic families

Flatness on a real interval gives the identities `(prim n)' = layer n + z * prim (n+1)`
by Gaussian integration by parts. Evenness fixes the primitives at the origin.
Taylor estimates propagate their exponential bound to compact subsets of the region.
On the contour, the same integration by parts expresses the original integral as
`s^n` times a residual period. Its norm tends to zero for sufficiently small nonzero s.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Primitive

variable {F : ℂ → ℂ → ℂ} {U : Set ℂ} {c s : ℂ} {d C R : ℝ}

def period (F : ℂ → ℂ → ℂ) (s c : ℂ) (R : ℝ) (n : ℕ) :=
  ∮ z in C(c,R), gauss s z * residual F n s z

lemma Disk.period_step (h : Disk F (sphere c R) d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hV : sphere c R ⊆ U) (hR : 0 < R)
    (hs : ‖s‖ ≤ d/2) (hs' : s ≠ 0) {n : ℕ} (hr : Regular F n) :
    period F s c R n = s * period F s c R (n+1) := by
  let f := fun j z => gauss s z * residual F j s z
  have hcont (j : ℕ) : ContinuousOn (f j) (sphere c R) :=
    (gauss_cont s).continuousOn.mul (h.residual_cont_z hd hC H hV hs j)
  have he : (∮ z in C(c,R), f n z / s - f (n+1) z) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun z => gauss s z * prim F (n+1) z) hR.le
      (fun _ hz => (h.deriv_step hd hC H hV hs hs' hr hz).hasDerivWithinAt)
  simp only [div_eq_inv_mul] at he
  have h₁ : CircleIntegrable (fun z => s⁻¹ * f n z) c R :=
    ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul (hcont n))
  rw [circleIntegral.integral_sub h₁ (ContinuousOn.circleIntegrable hR.le (hcont (n+1))),
    circleIntegral.integral_const_mul, sub_eq_zero] at he
  change s⁻¹ * period F s c R n = period F s c R (n+1) at he
  rw [← he, mul_inv_cancel_left₀ hs']

lemma Disk.period_iterate (h : Disk F (sphere c R) d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hV : sphere c R ⊆ U) (hR : 0 < R)
    (hs : ‖s‖ ≤ d/2) (hs' : s ≠ 0) (hr : ∀ n, Regular F n) (n : ℕ) :
    (∮ z in C(c,R), gauss s z * F s z) = s^n * period F s c R n := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact circleIntegral.integral_congr hR.le
      (fun z hz => congrArg (gauss s z * ·) (h.residual_zero hd hs hz).symm)
  | succ n ih =>
    rw [ih,h.period_step hd hC H hV hR hs hs' (hr n),pow_succ,mul_assoc]

lemma Disk.residual_bound (h : Disk F (sphere c R) d C) (hd : 0 < d) (hC : 0 < C)
    (hR : 0 < R) (hr : ∀ n, Regular F n) (hb : Bound F (sphere c R)) :
    ∃ B > 0, ∃ D > 0, ∀ s : ℂ, ‖s‖ ≤ d/2 →
      ∀ z ∈ sphere c R, ∀ n : ℕ, ‖residual F n s z‖ ≤ D * B^n := by
  obtain ⟨E,hE,K,hK,hb⟩ := hb
  let B := max E d⁻¹
  have hB : 0 < B := hE.trans_le (le_max_left _ _)
  refine ⟨B,hB,3*C + (R+‖c‖)*K*B,by positivity,fun s hs z hz n => ?_⟩
  have hz' : ‖z‖ ≤ R + ‖c‖ := by
    rw [← mem_sphere_iff_norm.mp hz]
    exact norm_le_norm_sub_add z c
  have hT : ‖tail F n s z‖ ≤ 2*C * B^n := enlarge (by positivity) (by positivity)
    (h.tail_bound hd hC hs hz n) le_rfl (le_max_right _ _)
  have hL : ‖layer F n z‖ ≤ C * B^n := enlarge hC.le (by positivity)
    (h.bound hd hz n) le_rfl (le_max_right _ _)
  have hP : ‖prim F (n+1) z‖ ≤ K * B^(n+1) := enlarge hK.le hE.le
    (hb z hz _) le_rfl (le_max_left _ _)
  rw [residual, (hr n).deriv_eq]
  calc
    _ ≤ 2*C * B^n + (C * B^n + (R + ‖c‖) * (K * B^(n+1))) := by
      refine (norm_sub_le _ _).trans (add_le_add hT ((norm_add_le _ _).trans (add_le_add hL ?_)))
      rw [norm_mul]
      exact mul_le_mul hz' hP (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma vanish_of_bound {B D : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hsmall : ‖s‖ * B < 1)
    (hiter : ∀ n : ℕ, (∮ z in C(c,R), gauss s z * F s z) = s^n * period F s c R n)
    (hb : ∀ z ∈ sphere c R, ∀ n : ℕ, ‖residual F n s z‖ ≤ D * B^n) :
    Vanish F s c R := by
  obtain ⟨M,hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn (gauss_cont s).continuousOn
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsmall).const_mul
    (2 * π * R * (max 1 M * D))
  rw [mul_zero] at hlim
  unfold Vanish
  rw [← norm_le_zero_iff]
  refine ge_of_tendsto hlim (Eventually.of_forall (fun n => ?_))
  rw [hiter n,norm_mul,norm_pow]
  have hper : ‖period F s c R n‖ ≤ 2 * π * R * (max 1 M * (D * B^n)) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hR.le
    intro z hz
    rw [norm_mul]
    exact mul_le_mul ((hM z hz).trans (le_max_right _ _)) (hb z hz n)
      (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hper (by positivity : 0 ≤ ‖s‖^n)).trans_eq ?_
  rw [mul_pow]
  ring

theorem Region.small_periods {l : Filter ℝ} [l.NeBot] (H : Region F U)
    (hl : l ≤ 𝓝[>] 0) (hf : Flat l F) (he : ∀ s z, F s (-z) = F s z)
    (hc : IsPreconnected U) (hR : 0 < R) (hV : sphere c R ⊆ U) :
    ∃ δ > 0, ∀ s : ℂ, ‖s‖ ≤ δ → s ≠ 0 → Vanish F s c R := by
  have hr := H.regular hl hf
  have hk := isCompact_sphere c R
  have hp := H.compact_bound hr he hc hV hk
  obtain ⟨d,hd,C,hC,h⟩ := compact_disk hk (fun w hw => H.analytic _ (hV hw))
  obtain ⟨B,hB,D,_,hb⟩ := h.residual_bound hd hC hR hr hp
  refine ⟨min (d/2) (1/2/B), by positivity, fun s hs hs' => ?_⟩
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hs
  have hsmall : ‖s‖ * B < 1 := ((le_div_iff₀ hB).mp hs₂).trans_lt (by norm_num)
  exact vanish_of_bound hR hB hsmall (h.period_iterate hd hC H hV hR hs₁ hs' hr) (hb s hs₁)

end Primitive

/-- Flatness of the real Gaussian integral implies vanishing periods on every circle
in the connected analytic region for sufficiently small negative variance. -/
theorem flat_contour {l : Filter ℝ} [l.NeBot] {F : ℂ → ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hl : l ≤ 𝓝[>] 0) (hf : Flat l F) (he : ∀ s z, F s (-z) = F s z)
    (hu : IsOpen U) (hc : IsPreconnected U) (ho : (0:ℂ) ∈ U)
    (ha : ∀ z ∈ U, AnalyticAt ℂ (Function.uncurry F) (0,z))
    (hr : 0 < R) (hs : sphere c R ⊆ U) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Vanish F (-(t:ℂ)) c R := by
  have H : Primitive.Region F U := ⟨hu,ho,ha⟩
  obtain ⟨δ,hδ,h⟩ := H.small_periods hl hf he hc hr hs
  filter_upwards [Primitive.small hδ] with t ht
  apply h
  · rw [norm_neg, Complex.norm_of_nonneg ht.1.le]
    exact ht.2
  · exact neg_ne_zero.mpr (by exact_mod_cast ht.1.ne')

end Low

end MMSE
