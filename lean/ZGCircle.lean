import ZSetup

/-! # Large circular contours with controlled phases -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

open Complex (I)

/-- Compactness of the finite torus gives simultaneous returns of all phases. -/
private lemma phase_height (S : Finset ℝ) (T : ℝ) :
    ∃ H : ℝ, T ≤ H ∧ ∀ x ∈ S, 1/2 < Real.cos (x*(2*H)) := by
  let K := max 1 T
  let f (n : ℕ) (x : S) := Circle.exp ((x:ℝ)*(2*(K*n)))
  obtain ⟨a,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq f
  have he : ∀ᶠ n : ℕ in atTop, ∀ x : S,
      1/2 < ((f (φ (n+1)) x / f (φ n) x : Circle) : ℂ).re := by
    refine eventually_all.mpr ?_
    intro x
    have hg := tendsto_pi_nhds.mp ht x
    have hh := (hg.comp (tendsto_add_atTop_nat 1)).div' hg
    rw [div_self'] at hh
    have hc : Continuous (fun z : Circle => (z : ℂ).re) :=
      Complex.continuous_re.comp continuous_subtype_val
    exact ((hc.tendsto 1).comp hh).eventually_const_lt (by norm_num)
  obtain ⟨n,hn⟩ := he.exists
  let H := K*((φ (n+1):ℝ)-φ n)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hdiff : (φ n : ℝ) + 1 ≤ φ (n+1) := by
    exact_mod_cast Nat.succ_le_of_lt (hφ (Nat.lt_succ_self n))
  refine ⟨H,(le_max_right 1 T).trans (le_mul_of_one_le_right hK.le (by linarith)),?_⟩
  intro x hx
  have h := hn ⟨x,hx⟩
  dsimp only [f] at h
  rw [←Circle.exp_sub,Circle.coe_exp,Complex.exp_ofReal_mul_I_re] at h
  rw [show x*(2*H) = x*(2*(K*φ (n+1))) - x*(2*(K*φ n)) by unfold H; ring]
  exact h

private lemma phase_margin (S : Finset ℝ) (W : Finset ℂ) (hw : ∀ w ∈ W, 0 < w.im) :
    ∃ η : ℝ, 0 < η ∧ (∀ w ∈ W, η < w.im) ∧ ∀ x ∈ S, |x| *(2*η) < 1/2 := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ w ∈ W, t < w.im :=
    (eventually_all_finite W.finite_toSet).mpr fun w h => h0.eventually_lt_const (hw w h)
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ S, |x| *(2*t) < 1/2 :=
    (eventually_all_finite S.finite_toSet).mpr fun x _ =>
      ((h0.const_mul 2).const_mul |x|).eventually_lt_const (by norm_num)
  exact (eventually_mem_nhdsWithin.and (h1.and h2)).exists

private lemma phase_compare {x y t η : ℝ} (h : |x| *(2*η) < 1/2)
    (ht : 1/2 < Real.cos (x*t)) (hy : |y-t| ≤ 2*η) : 0 < Real.cos (x*y) := by
  have hv := Real.abs_cos_sub_cos_le (x*t) (x*y)
  rw [←mul_sub,abs_mul,abs_sub_comm t y] at hv
  have hu := (le_abs_self _).trans (hv.trans (mul_le_mul_of_nonneg_left hy (abs_nonneg _)))
  linarith

private lemma center_distance (z : ℂ) (H : ℝ) :
    dist z (↑H*I)^2 = z.re^2 + (z.im-H)^2 := by
  rw [dist_eq_norm,Complex.sq_norm]
  simp [Complex.normSq_apply,sq]


private lemma inside_high_circle (W : Finset ℂ) {η : ℝ} (hW : ∀ w ∈ W, η < w.im) :
    ∀ᶠ H : ℝ in atTop, ∀ w ∈ W, w ∈ ball (↑H*I) (H-η) := by
  refine (eventually_all_finite W.finite_toSet).mpr ?_
  intro w hw
  have hp := sub_pos.mpr (hW w hw)
  filter_upwards [eventually_gt_atTop η,
    eventually_gt_atTop ((w.re^2+w.im^2)/(2*(w.im-η)))] with H hH h
  rw [mem_ball,←sq_lt_sq₀ dist_nonneg (sub_pos.mpr hH).le,center_distance]
  have hh := (div_lt_iff₀ (by positivity : 0 < 2*(w.im-η))).mp h
  nlinarith [sq_nonneg η]

private lemma circle_caps {M H η : ℝ} (hη : 0 < η) (hM : M^2+3*η^2 < 2*H*η)
    {z : ℂ} (hz : z ∈ sphere (↑H*I) (H-η)) (hx : |z.re| ≤ M) :
    |z.im-0| ≤ 2*η ∨ |z.im-2*H| ≤ 2*η := by
  rw [mem_sphere] at hz
  have hv : |z.im-H| ≤ H-η := by
    have hi := Complex.abs_im_le_norm (z-↑H*I)
    rw [dist_eq_norm] at hz
    simpa using hi.trans_eq hz
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  have hh := center_distance z H
  rw [hz] at hh
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hsq
  have he : z.im ≤ 2*η ∨ 2*H-2*η ≤ z.im := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  rcases he with he|he
  · left
    rw [abs_le]
    constructor <;> linarith
  right
  rw [abs_le]
  constructor <;> linarith

/-- A circle enclosing the prescribed points in the upper half-plane. In the vertical strip,
all phases have positive real part on the contour and along a segment from the origin. -/
theorem big_circle (S : Finset ℝ) (W : Finset ℂ) (hw : ∀ w ∈ W, 0 < w.im) (M : ℝ) :
    ∃ (c : ℂ) (R : ℝ), 0 < R ∧
      (∀ w ∈ W, w ∈ ball c R ∧ -w ∉ closedBall c R) ∧
      (∀ z ∈ sphere c R, |z.re| ≤ M → ∀ x ∈ S, 0 < Real.cos (x*z.im)) ∧
      ∃ v ∈ sphere c R, ∀ z ∈ segment ℝ (0:ℂ) v, ∀ x ∈ S, 0 < Real.cos (x*z.im) := by
  obtain ⟨η,hη,hW,hS⟩ := phase_margin S W hw
  have hstrip : ∀ᶠ H : ℝ in atTop, M^2+3*η^2 < 2*H*η := by
    filter_upwards [eventually_gt_atTop ((M^2+3*η^2)/(2*η))] with H h
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*η)).mp h]
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventually_gt_atTop η).and ((inside_high_circle W hW).and hstrip))
  obtain ⟨H,hH,hc⟩ := phase_height S T
  obtain ⟨hR,hi,hM⟩ := hT H hH
  have hp := sub_pos.mpr hR
  have h0 (x : ℝ) : 1/2 < Real.cos (x*0) := by norm_num
  refine ⟨↑H*I,H-η,hp,fun w h => ⟨hi w h,?_⟩,?_,↑η*I,?_,?_⟩
  · intro hn
    rw [mem_closedBall,dist_eq_norm] at hn
    have ht := (Complex.abs_im_le_norm _).trans hn
    simp only [Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,Complex.neg_im] at ht
    linarith [(abs_le.mp ht).1,hw w h]
  · intro z hz hx x h
    rcases circle_caps hη hM hz hx with hy|hy
    · exact phase_compare (hS x h) (h0 x) hy
    exact phase_compare (hS x h) (hc x h) hy
  · rw [mem_sphere,←sq_eq_sq₀ dist_nonneg hp.le,center_distance]
    simp only [Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  intro z hz x h
  apply phase_compare (hS x h) (h0 x)
  erw [segment_eq_image] at hz
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hz
  simp only [smul_zero,zero_add,sub_zero]
  erw [Complex.real_smul]
  simp [abs_of_nonneg ht,abs_of_pos hη]
  exact mul_le_mul_of_nonneg_right (by linarith) hη.le

end Low

end MMSE
