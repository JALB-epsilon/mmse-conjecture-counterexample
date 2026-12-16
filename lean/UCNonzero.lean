import UCScaling

/-! # Two perturbations suffice on a compact frequency rectangle -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Pattern

open Complex (I)

variable {n : ℕ} {h : ℝ} {S : Set ℂ}

private lemma uniform_wave (hc : IsCompact S) :
    ∀ᶠ u : ℝ in 𝓝 2, ∀ ζ ∈ S, 0 < (Mellin.wave ζ u / Mellin.wave ζ 2).re := by
  apply hc.eventually_forall_of_forall_eventually
  intro ζ _
  have hw : Mellin.wave ζ 2 ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have ha : ContinuousAt (fun z : ℝ × ℂ => Mellin.wave z.2 z.1) (2, ζ) :=
    ContinuousAt.cpow (f := fun z : ℝ × ℂ => (z.1 : ℂ))
      (g := fun z => -I*z.2) (by fun_prop) (by fun_prop)
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)))
  have hb : ContinuousAt (fun z : ℝ × ℂ => Mellin.wave z.2 2) (2, ζ) :=
    (Mellin.wave_continuous (by norm_num : (0:ℝ)<2)).continuousAt.comp continuousAt_snd
  have hd : ContinuousAt (fun z : ℝ × ℂ =>
      (Mellin.wave z.2 z.1 / Mellin.wave z.2 2).re) (2, ζ) :=
    Complex.continuous_re.continuousAt.comp (ha.div hb hw)
  exact hd.tendsto.eventually_const_lt (by simp [div_self hw])

private lemma gate_ne (hh : 1 < h)
    (hw : ∀ u ∈ Icc 2 (2*h), 0 < (Mellin.wave ζ u / Mellin.wave ζ 2).re) :
    gateIntegral h ζ ≠ 0 := by
  have hh' : 2 < 2*h := by linarith
  let g (u : ℝ) := Mellin.wave ζ u / Mellin.wave ζ 2
  have hg : ContinuousOn g (Icc 2 (2*h)) :=
    fun u hu => ((Mellin.wave_continuousAt ζ
      (lt_of_lt_of_le (by norm_num) hu.1)).div_const _).continuousWithinAt
  have hi : IntegrableOn g (Ioc 2 (2*h)) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpos := intervalIntegral.integral_pos hh'
    (f := fun u => (g u).re) (Complex.continuous_re.comp_continuousOn hg)
    (fun u hu => (hw u (Ioc_subset_Icc_self hu)).le)
    ⟨2, left_mem_Icc.mpr hh'.le, hw _ (left_mem_Icc.mpr hh'.le)⟩
  rw [intervalIntegral.integral_of_le hh'.le] at hpos
  erw [integral_re hi] at hpos
  intro he
  rw [gateIntegral, neg_eq_zero, intervalIntegral.integral_of_le hh'.le] at he
  unfold g at hpos
  erw [integral_div, he, zero_div, map_zero] at hpos
  exact lt_irrefl _ hpos

theorem gate_nonzero_on_compact (hc : IsCompact S) :
    ∃ h : ℝ, 1 < h ∧ ∀ ζ ∈ S, gateIntegral h ζ ≠ 0 := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (uniform_wave hc)
  obtain ⟨h, hh, hh'⟩ := exists_between (show 1 < b/2 by linarith [hab.2])
  refine ⟨h, hh, fun ζ hz => gate_ne hh fun u hu => ?_⟩
  exact hsub (show u ∈ Ioo a b from
    ⟨hab.1.trans_le hu.1, hu.2.trans_lt (by linarith)⟩) ζ hz


private lemma moment_index (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ)) :
    ∃ n : ℕ, K < n ∧ 2*(n+1)+1 ≤ k := by
  let n := ⌊K⌋₊ + 1
  have h₁ : K < (n : ℝ) := by
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h₂ : (n : ℝ) ≤ K+1 := by
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by linarith)) _
  have h₃ : 2*(n+1) < k := by
    have hx : (2:ℝ)*((n:ℝ)+1) < k := by linarith
    exact_mod_cast hx
  exact ⟨n, h₁, h₃⟩

/-- The threshold limit is joint in the packet parameter and frequency. -/
theorem score_gap (p : Pattern k d) (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ))
    (hh : 1 ≤ h) (hz : |ζ.im| ≤ K) :
    Tendsto (fun z : ℝ × ℂ => (z.1 : ℂ)^(-1+I*z.2) *
      (p.score z.1 z.2 / (tiny p.base z.1 : ℂ) -
        p.score (h*z.1) z.2 / (tiny p.base (h*z.1) : ℂ)))
      (atTop ×ˢ 𝓝 ζ) (𝓝 (-(∫ u in (2:ℝ)..2*h, (u : ℂ)^(-I*ζ)))) := by
  obtain ⟨_, hn, hkn⟩ := moment_index hK hk
  exact p.score_gap_limit hh hkn (hz.trans_lt hn)

theorem pair_nonzero_compact (p : Pattern k d) (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ))
    (hc : IsCompact S) (hs : ∀ ζ ∈ S, |ζ.im| ≤ K) :
    ∃ h : ℝ, 1 < h ∧ ∀ᶠ N : ℝ in atTop, ∀ ζ ∈ S,
      p.score N ζ ≠ 0 ∨ p.score (h*N) ζ ≠ 0 := by
  obtain ⟨h, hh, he⟩ := gate_nonzero_on_compact hc
  refine ⟨h, hh, ?_⟩
  have hev : ∀ᶠ z : ℝ × ℂ in atTop ×ˢ 𝓝ˢ S,
      p.score z.1 z.2 ≠ 0 ∨ p.score (h*z.1) z.2 ≠ 0 := by
    rw [hc.prod_nhdsSet_eq_biSup]
    refine eventually_iSup.mpr fun ζ => eventually_iSup.mpr fun hz => ?_
    filter_upwards [(p.score_gap hK hk hh.le (hs ζ hz)).eventually (eventually_ne_nhds
      (show -(∫ u in (2:ℝ)..2*h, (u : ℂ)^(-I*ζ)) ≠ 0 from he ζ hz))] with z hn
    by_contra! hzero
    exact hn (by rw [hzero.1, hzero.2, zero_div, zero_div, sub_zero, mul_zero])
  exact hev.curry.mono fun _ hw => hw.self_of_nhdsSet

/-- One pair of packets excludes common zeros on any prescribed frequency
rectangle once the packet parameter is sufficiently large. -/
theorem pair_nonzero (p : Pattern k d) (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ)) (R : ℝ) :
    ∃ h : ℝ, 1 < h ∧ ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.re| ≤ R → |ζ.im| ≤ K →
      p.score N ζ ≠ 0 ∨ p.score (h*N) ζ ≠ 0 := by
  let S := {z : ℂ | |z.re| ≤ R ∧ |z.im| ≤ K}
  have hc : IsCompact S := by
    refine (isCompact_closedBall (0:ℂ) (R+K)).of_isClosed_subset
      ((isClosed_le Complex.continuous_re.abs continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const)) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1 hz.2)
  obtain ⟨h, hh, he⟩ := p.pair_nonzero_compact hK hk hc (fun _ hz => hz.2)
  exact ⟨h, hh, he.mono fun _ hn ζ ha hb => hn ζ ⟨ha, hb⟩⟩

end Pattern

end Inverse

end MMSE
