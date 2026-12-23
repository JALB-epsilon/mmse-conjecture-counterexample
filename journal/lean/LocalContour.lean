import ZPContour

/-!
# Local evenness in the contour lemma

Only the germ at (0,0) enters the initial values of the primitives.
Each power may have its own radius threshold. The coefficient argument
adapts ZPLeading.lean and ZPFlat.lean. Propagation and the final period
estimate follow ZPPropagation.lean and ZPContour.lean.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology Real NNReal ENNReal
namespace MMSE.Low.Primitive

variable {F G : ℂ → ℂ → ℂ} {U V : Set ℂ} {c w s : ℂ} {R : ℝ}

/-- Equality of two function germs implies equality of the corresponding
divided differences, including the derivative at the origin. -/
lemma dslope_germ {f g : ℂ → ℂ} (he : f =ᶠ[𝓝 0] g) :
    dslope f 0 =ᶠ[𝓝 0] dslope g 0 := by
  filter_upwards [he] with z hz
  by_cases h : z = 0
  · rw [h,dslope_same,dslope_same,he.deriv_eq]
  rw [dslope_of_ne f h,dslope_of_ne g h,slope_def_field,slope_def_field,hz,he.eq_of_nhds]

lemma prim_germ (he : ∀ᶠ z : ℂ in 𝓝 0, ∀ᶠ s : ℂ in 𝓝 0, F s z = G s z)
    (n : ℕ) : prim F n =ᶠ[𝓝 0] prim G n := by
  induction n with
  | zero => simp [prim]
  | succ n ih =>
    rw [prim,prim]
    apply dslope_germ
    filter_upwards [he,ih.deriv] with z hz h
    have hv : (fun s => F s z) =ᶠ[𝓝 0] (fun s => G s z) := hz
    simp only [layer,coeff,h,hv.iteratedDeriv_eq n]

lemma prim_zero_local (he : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), F p.1 (-p.2) = F p.1 p.2)
    (n : ℕ) : prim F n 0 = 0 := by
  let G : ℂ → ℂ → ℂ := fun s z => (F s z + F s (-z))/2
  have hg (s z : ℂ) : G s (-z) = G s z := by simp only [G,neg_neg,add_comm]
  have eq : ∀ᶠ z : ℂ in 𝓝 0, ∀ᶠ s : ℂ in 𝓝 0, F s z = G s z := by
    obtain ⟨A,ha,B,hb,h⟩ := mem_nhds_prod_iff.mp he
    filter_upwards [hb] with z hz
    filter_upwards [ha] with s hs
    have e : F s (-z) = F s z := h (show (s,z) ∈ A ×ˢ B from ⟨hs,hz⟩)
    dsimp [G]
    rw [e]
    ring
  exact (prim_germ eq n).eq_of_nhds.trans (prim_zero hg n)

/-- Flatness with the radius quantified inside the order. -/
def OrderFlat (l : Filter ℝ) (F : ℂ → ℂ → ℂ) :=
  ∀ n : ℕ, ∀ᶠ r : ℝ in 𝓝[>] 0,
    Tendsto (fun s : ℝ => (∫ t : ℝ in -r..r, gauss s t * F s t) / (s:ℂ)^n) l (𝓝 0)

section
variable {s r e d C : ℝ} {l : Filter ℝ} {n : ℕ}

/-- A real Gaussian has mass at least proportional to s on the smaller interval. -/
private lemma order_weight_min (hs : 0 < s) (hs' : s ≤ r) (hs1 : s ≤ 1) :
    s * Real.exp (-1) ≤ ∫ t : ℝ in -r..r, Real.exp (-t^2/(2*s)) * (1/2) := by
  let f := fun t : ℝ => Real.exp (-t^2/(2*s)) * (1/2)
  have h : Continuous f := by unfold f; fun_prop
  calc
    _ = ∫ _ : ℝ in -s..s, Real.exp (-1) * (1/2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ t : ℝ in -s..s, f t := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (h.intervalIntegrable _ _) (fun t ht => ?_)
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
      nlinarith [sq_le_sq' ht.1 ht.2]
    _ ≤ _ := intervalIntegral.integral_mono_interval (neg_le_neg hs') (by linarith) hs'
      (Eventually.of_forall (fun t => by change 0 ≤ f t; unfold f; positivity))
      (h.intervalIntegrable _ _)

private lemma order_projection_min {f : ℝ → ℂ} {a : ℂ}
    (hf : ContinuousOn (fun t : ℝ => gauss s t * f t) (uIcc (-r) r))
    (hs : 0 < s) (hs' : s ≤ r) (hs1 : s ≤ 1)
    (ha : ∀ t ∈ uIcc (-r) r, 1/2 ≤ (f t / a).re) :
    Real.exp (-1) ≤ (((∫ t : ℝ in -r..r, gauss s t * f t) / (s:ℂ)) / a).re := by
  let g := fun t : ℝ => gauss s t * f t / a
  have hg : ContinuousOn g (uIcc (-r) r) := hf.div_const _
  have hk : ContinuousOn (fun t => Complex.reCLM (g t)) (uIcc (-r) r) :=
    Complex.reCLM.continuous.comp_continuousOn hg
  rw [div_right_comm, Complex.div_ofReal_re, le_div_iff₀ hs, mul_comm]
  erw [← intervalIntegral.integral_div (a := -r) (b := r) (μ := volume) a
      (fun t : ℝ => gauss s t * f t)]
  change _ ≤ Complex.reCLM (∫ t : ℝ in -r..r, g t)
  erw [← Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume))]
  refine (order_weight_min hs hs' hs1).trans
    (intervalIntegral.integral_mono_on (by linarith)
      ((show Continuous (fun t : ℝ => Real.exp (-t^2/(2*s)) * (1/2)) by fun_prop).intervalIntegrable _ _)
      hk.intervalIntegrable ?_)
  intro t ht
  change _ ≤ (g t).re
  unfold g
  rw [mul_div_assoc, real_weight, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (ha t (by rwa [uIcc_of_le (by linarith : -r ≤ r)]))
    (Real.exp_pos _).le

/-- A flat weighted integral of a jointly continuous germ has zero constant term. -/
lemma order_flat_zero [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hf : OrderFlat l F) (he : 0 < e) (hd : 0 < d)
    (h : ContinuousOn (Function.uncurry F) (closedBall (0:ℂ) e ×ˢ closedBall (0:ℂ) d)) :
    F 0 0 = 0 := by
  by_contra hn
  let p := fun z : ℂ × ℂ => (F z.1 z.2 / F 0 0).re
  have hp : ContinuousAt p (0,0) :=
    Complex.continuous_re.continuousAt.comp
      ((h.continuousAt (prod_mem_nhds (closedBall_mem_nhds _ he)
        (closedBall_mem_nhds _ hd))).div_const _)
  have h1 : 1/2 < p (0,0) := by simp [p, div_self hn]; norm_num
  have h2 := hp.tendsto.eventually_const_le h1
  obtain ⟨δ,hδ,hbox⟩ := nhds_basis_closedBall.mem_iff.mp h2
  obtain ⟨r,hr,hr'⟩ := ((hf 1).and (small (lt_min hd hδ))).exists
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp (hr.div_const (F 0 0))
  simp only [Function.comp_def, zero_div, Complex.zero_re, pow_one] at hlim
  apply (Real.exp_pos (-1)).not_ge
  refine ge_of_tendsto hlim ?_
  filter_upwards [((small (lt_min (lt_min he hr'.1) one_pos)).filter_mono hl)] with s hs
  obtain ⟨hs,hse,hsr,hs1⟩ := show 0 < s ∧ s ≤ e ∧ s ≤ r ∧ s ≤ 1 from
    ⟨hs.1, (le_min_iff.mp (le_min_iff.mp hs.2).1).1, (le_min_iff.mp (le_min_iff.mp hs.2).1).2,
      (le_min_iff.mp hs.2).2⟩
  obtain ⟨hrd,hrδ⟩ := le_min_iff.mp hr'.2
  apply order_projection_min (f := fun t : ℝ => F s t) (integrand_cont h hr'.1 hrd hs hse)
    hs hsr hs1
  intro t ht
  have hst : ((s:ℂ),(t:ℂ)) ∈ closedBall ((0,0) : ℂ × ℂ) δ := by
    rw [mem_closedBall, Prod.dist_eq]
    apply max_le _ (mem_closedBall.mp (lift_interval hr'.1 hrδ ht))
    simpa only [dist_zero_right, Complex.norm_of_nonneg hs.le] using hsr.trans hrδ
  exact hbox hst

lemma Disk.order_flat_start (h : Disk F (closedBall 0 d) d C) (hd : 0 < d)
    (hl : l ≤ 𝓝[>] 0) (hf : OrderFlat l F) : OrderFlat l (residual F 0) := by
  intro n
  filter_upwards [hf n,small hd] with r hr hr'
  refine hr.congr' ?_
  filter_upwards [(small (half_pos hd)).filter_mono hl] with s hs
  have hb : ‖(s:ℂ)‖ ≤ d/2 := (Complex.norm_of_nonneg hs.1.le).trans_le hs.2
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (gauss s t * ·) (h.residual_zero hd hb (lift_interval hr'.1 hr'.2 ht)).symm

lemma Disk.order_flat_step (h : Disk F (closedBall 0 d) d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hU : closedBall (0:ℂ) d ⊆ U) (hR : Regular F n)
    (hl : l ≤ 𝓝[>] 0) (hf : OrderFlat l (residual F n)) : OrderFlat l (residual F (n+1)) := by
  intro j
  filter_upwards [hf (j+1),small hd] with r hr hr'
  have hb := boundary hr'.1.ne' j (prim F (n+1) r)
  have hb' := boundary (neg_ne_zero.mpr hr'.1.ne') j (prim F (n+1) (↑(-r) : ℂ))
  have hlim := hr.sub ((hb.sub hb').mono_left hl)
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [(small (half_pos hd)).filter_mono hl] with s hs
  rw [h.real_step hd hC H hU hR hr'.1 hr'.2 hs.1 hs.2, pow_succ]
  ring

theorem Region.order_regular [l.NeBot] (H : Region F U) (hl : l ≤ 𝓝[>] 0) (hf : OrderFlat l F) :
    ∀ n, Regular F n := by
  obtain ⟨d,hd,_,hU,C,hC,h⟩ := H.disk H.zero
  have hreg (n : ℕ) (hn : OrderFlat l (residual F n)) : Regular F n :=
    (h.regular_iff hd hC (mem_closedBall_self hd.le) n).mpr
      (order_flat_zero hl hn (half_pos hd) hd (h.residual_cont hd hC H hU n))
  have hflat (n : ℕ) : OrderFlat l (residual F n) := by
    induction n with
    | zero => exact h.order_flat_start hd hl hf
    | succ n ih => exact h.order_flat_step hd hC H hU (hreg n ih) hl ih
  exact fun n => hreg n (hflat n)

end

private lemma Region.transfer_local (H : Region F U) (hr : ∀ n, Regular F n)
    (x : ℂ) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[U] x, (Bound F {x} → Bound F {y}) ∧ (Bound F {y} → Bound F {x}) := by
  obtain ⟨d,hd,hd',hU,C,hC,h⟩ := H.disk hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos (half_pos hd)))]
    with y hy
  have hY : closedBall y (d/2) ⊆ closedBall x d :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hy])
  constructor
  · intro hX
    apply (H.expand hr hU h hd hC hd hd' (Subset.refl _) hX).mono
    exact singleton_subset_iff.mpr (closedBall_subset_closedBall (by linarith : d/2/2 ≤ d/2) hy)
  · intro hb
    apply (H.expand hr hU h hd hC (half_pos hd) (by linarith) hY hb).mono
    exact singleton_subset_iff.mpr (mem_closedBall_comm.mp hy)

lemma Region.point_bound_local (H : Region F U) (hr : ∀ n, Regular F n)
    (he : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), F p.1 (-p.2) = F p.1 p.2) (hc : IsPreconnected U) (hw : w ∈ U) : Bound F {w} := by
  apply hc.induction₂' (fun x y => Bound F {x} → Bound F {y}) (H.transfer_local hr)
    (fun _ _ _ _ _ _ h g => g ∘ h) H.zero hw
  exact ⟨1,one_pos,1,one_pos,by simp [prim_zero_local he]⟩

theorem Region.compact_bound_local (H : Region F U) (hr : ∀ n, Regular F n)
    (he : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), F p.1 (-p.2) = F p.1 p.2) (hc : IsPreconnected U)
    (hV : V ⊆ U) (hk : IsCompact V) : Bound F V := by
  refine hk.induction_on (p := Bound F) ⟨1,one_pos,1,one_pos,by simp⟩
    (fun _ _ h g => g.mono h) (fun _ _ h g => h.union g) ?_
  intro x hx
  obtain ⟨d,hd,hd',hU,C,hC,h⟩ := H.disk (hV hx)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos hd)),
    H.expand hr hU h hd hC hd hd' (Subset.refl _) (H.point_bound_local hr he hc (hV hx))⟩

private lemma vanish_of_bound_local {B D : ℝ} (hR : 0 < R) (hB : 0 < B)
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

theorem Region.small_periods_local {l : Filter ℝ} [l.NeBot] (H : Region F U)
    (hl : l ≤ 𝓝[>] 0) (hf : OrderFlat l F) (he : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), F p.1 (-p.2) = F p.1 p.2)
    (hc : IsPreconnected U) (hR : 0 < R) (hV : sphere c R ⊆ U) :
    ∃ δ > 0, ∀ s : ℂ, ‖s‖ ≤ δ → s ≠ 0 → Vanish F s c R := by
  have hr := H.order_regular hl hf
  have hk := isCompact_sphere c R
  have hp := H.compact_bound_local hr he hc hV hk
  obtain ⟨d,hd,C,hC,h⟩ := compact_disk hk (fun w hw => H.analytic _ (hV hw))
  obtain ⟨B,hB,D,_,hb⟩ := h.residual_bound hd hC hR hr hp
  refine ⟨min (d/2) (1/2/B), by positivity, fun s hs hs' => ?_⟩
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hs
  have hsmall : ‖s‖ * B < 1 := ((le_div_iff₀ hB).mp hs₂).trans_lt (by norm_num)
  exact vanish_of_bound_local hR hB hsmall (h.period_iterate hd hC H hV hR hs₁ hs' hr) (hb s hs₁)

#print axioms Region.small_periods_local

end MMSE.Low.Primitive
