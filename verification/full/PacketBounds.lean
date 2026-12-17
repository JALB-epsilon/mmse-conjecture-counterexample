import UPUniform
import UWPrepared
import UCNonzero

/-!
# Polynomial upper bounds in Lemma 11

This supplement follows UPProfile.lean with the logarithmic cutoff
2 log N in place of a constant times N. Both outer regions still
give the required integrable majorant. The middle region now costs
only a power of N. All constants in the powers are deliberately loose.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Inverse.Pattern.Paper

variable {d C N x : ℝ} {p : Pattern 1000000 d} {s : ℂ}

def cutoff (N : ℝ) := 2 * Real.log N

lemma exp_cutoff (hn : 0 < N) : Real.exp (cutoff N) = N^2 := by
  rw [cutoff, two_mul, Real.exp_add, Real.exp_log hn, sq]

structure Range (C d N : ℝ) : Prop where
  base : 1000 ≤ N
  large : 16 ≤ N+C
  dist : 1 ≤ d
  room_large : 10^18 ≤ cutoff N
  offset : C ≤ cutoff N
  extent : 1000000 * Real.log d ≤ cutoff N
  lim : N+C ≤ Real.exp (cutoff N)
  coefficient : d+2*(N+C)*d ≤ Real.exp (cutoff N)
  cost : Cloud.cancellationCost ≤ Real.exp (cutoff N)

lemma valid_range (hc : 16 ≤ C) (hd : 1 ≤ d) : ∀ᶠ N : ℝ in atTop, Range C d N := by
  have ht : Tendsto cutoff atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (1000:ℝ), eventually_ge_atTop C,
    eventually_ge_atTop (5*d), eventually_ge_atTop Cloud.cancellationCost,
    ht.eventually (eventually_ge_atTop (10^18:ℝ)),ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop (1000000*Real.log d))] with N hn hC hd' hk h₀ h₁ h₂
  have he := exp_cutoff (by linarith : 0 < N)
  refine ⟨hn,by linarith,hd,h₀,h₁,h₂,?_,?_,?_⟩
  · rw [he]
    nlinarith
  · rw [he]
    have hu : 0 ≤ d := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hC hu,
      mul_le_mul_of_nonneg_left hd' (by linarith : 0 ≤ N)]
  · rw [he]
    nlinarith

lemma Range.c_le (h : Range C d N) : C ≤ Real.exp (cutoff N) :=
  h.offset.trans (by linarith [Real.add_one_le_exp (cutoff N)])

lemma Range.denominator (h : Range C d N) :
    N+C+10*Real.log (N+C)+4 ≤ N+12*cutoff N := by
  have hl : Real.log (N+C) ≤ cutoff N :=
    (Real.log_le_iff_le_exp (by linarith [h.large] : 0 < N+C)).mpr h.lim
  linarith [h.room_large,h.offset]

variable (r : p.RegularAt C N) (h : Range C d N)
include r h

lemma low_signal (hs : Sector (N+C) s) (ht : ‖s‖ = Real.exp x)
    (hx : x ≤ -cutoff N) :
    Real.exp (250001 * |x|) * ‖p.complexDiff N s‖ ≤
      Real.exp (-N+300000*cutoff N) * Real.exp (-|x|) := by
  have hd := Real.log_nonneg h.dist
  have hn := r.N_pos
  have hd' : 0 < d := by linarith [h.dist]
  have hu : √‖s‖*d ≤ Real.exp (x/3) := by
    rw [ht,←Real.exp_half]
    calc
      _ = Real.exp (x/2 + Real.log d) := by rw [Real.exp_add,Real.exp_log hd']
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h.extent,h.room_large])
  have hx' : x ≤ 0 := by linarith [h.room_large]
  have hv := r.matched.cancellation hs r.left r.right_large
    (hu.trans (Real.exp_le_one_iff.mpr (by linarith)))
  have hcar := Cloud.cancellationCost_pos
  have htop := r.C_pos
  have hnn : 0 ≤ √‖s‖*d := by positivity
  have hr := (Real.exp_pos (cutoff N)).le
  have h0 : ‖p.complexDiff N s‖ ≤
      Real.exp (cutoff N) * Real.exp (cutoff N)^4 * Real.exp (x/3)^1000000 *
         (Real.exp (cutoff N) * Real.exp (-N)) := by
    refine hv.trans ?_
    apply mul_le_mul _ (r.diff.trans (mul_le_mul_of_nonneg_right h.c_le (Real.exp_pos _).le))
      (Cloud.variation_nonneg _ _) (by positivity)
    gcongr
    · exact h.cost
    · exact h.lim
  apply (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans
  simp only [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,abs_of_nonpos hx']
  push_cast
  linarith only [hx,hx',h.room_large]


lemma mid_signal (hs : Sector (N+C) s) (ht : ‖s‖ = Real.exp x)
    (hx : |x| ≤ cutoff N) :
    Real.exp (250001 * |x|) * ‖p.complexDiff N s‖ ≤
      Real.exp (-N+300000*cutoff N) * Real.exp (-|x|) := by
  have hd : 0 ≤ d := by linarith [h.dist]
  have hv := (r.left.guarded hs).B_variation (r.right_large.guarded hs)
    hs.pos hs.norm_le hd r.left_bound r.right_bound
  have ht' := r.C_pos
  have hn := r.N_pos
  have he : 2 ≤ Real.exp (cutoff N) := by linarith [Real.add_one_le_exp (cutoff N),h.room_large]
  have h0 : ‖p.complexDiff N s‖ ≤
      Real.exp (cutoff N) * Real.exp (cutoff N) * Real.exp (cutoff N)^2 *
         (Real.exp (cutoff N) * Real.exp (-N)) := by
    rw [ht] at hv
    refine hv.trans ?_
    apply mul_le_mul _ (r.diff.trans (mul_le_mul_of_nonneg_right h.c_le (Real.exp_pos _).le))
      (Cloud.variation_nonneg _ _) (by positivity)
    gcongr
    · exact (le_abs_self x).trans hx
    · exact h.coefficient
  apply (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans
  simp only [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [hx,h.room_large]

lemma high_signal (hs : Sector (N+C) s) (ht : ‖s‖ = Real.exp x)
    (hx : cutoff N ≤ x) :
    Real.exp (250001 * |x|) * ‖p.complexDiff N s‖ ≤
      Real.exp (-N+300000*cutoff N) * Real.exp (-|x|) := by
  have h0 : 10^18 ≤ x := h.room_large.trans hx
  have hx0 : 0 ≤ x := by linarith
  have hcost : (4:ℝ)*10^10 ≤ Real.exp (cutoff N) := by
    linarith [Real.add_one_le_exp (cutoff N), h.room_large]
  have hu := r.left.B_spacing hs zero_le_one r.spaceL
  have hv := r.right_large.B_spacing hs zero_le_one r.spaceR
  have hh : ‖p.complexDiff N s‖ ≤
      Real.exp (cutoff N) * Real.exp (cutoff N)^4 * Real.exp (-Real.exp x / 128) := by
    refine (norm_sub_le _ _).trans ((add_le_add hu hv).trans ?_)
    rw [ht,one_pow,mul_one,←mul_add]
    have ht' : (p.left N).total + (p.right N).total ≤ 4 :=
      by linarith [r.left.total_le,r.right.total_le]
    refine (mul_le_mul_of_nonneg_left ht' (by positivity)).trans ?_
    rw [mul_comm _ (4:ℝ),←mul_assoc,←mul_assoc]
    have ha : 0 ≤ N+C := by linarith [h.large]
    gcongr
    exact h.lim
  apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
  simp only [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,abs_of_nonneg hx0]
  push_cast
  have hq : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have he := pow_le_pow_left₀ (by positivity) hq 2
  rw [sq (Real.exp _),←Real.exp_add,add_halves] at he
  have hN : 256*N ≤ Real.exp x := by
    have hh := Real.exp_le_exp.mpr hx
    rw [exp_cutoff (by linarith [h.base])] at hh
    nlinarith only [hh,h.base]
  nlinarith only [he,hN,mul_le_mul_of_nonneg_right h0 hx0,hx0,h.room_large]


theorem raw_bound : LogBound (N+C) 250001 (Real.exp (-N+300000*cutoff N)) (p.complexDiff N) := by
  refine ⟨h.large,(Real.exp_pos _).le,
    fun _ hs => (r.left.B_analytic hs).sub (r.right_large.B_analytic hs),?_⟩
  intro z hz
  have hs := log_sector h.large hz
  rcases le_total z.re (-cutoff N) with hn|hn
  · exact low_signal r h hs (Complex.norm_exp z) hn
  rcases le_total z.re (cutoff N) with ht|ht
  · exact mid_signal r h hs (Complex.norm_exp z) (abs_le.mpr ⟨hn,ht⟩)
  exact high_signal r h hs (Complex.norm_exp z) ht


omit r h

lemma decay_width {A D : ℝ} (hA : 16 ≤ A) (hd : A+10*Real.log A+4 ≤ D) :
    π / D ≤ width A := by
  unfold width
  have hl := Real.log_nonneg (by linarith : 1 ≤ A)
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hd

lemma powers (hn : 0 < N) (m : ℕ) :
    Real.exp ((m:ℝ) * Real.log N) = N^m := by
  rw [Real.exp_nat_mul, Real.exp_log hn]

/-- The polynomial loss in the packet estimate and the weighted norm.
The common strip includes the boundary. -/
theorem packet_upper (p : Pattern 1000000 d) :
    ∀ᶠ N : ℝ in atTop,
      (∀ ζ : ℂ, |ζ.im| ≤ 250000 →
        AnalyticAt ℂ (p.score N) ζ ∧
        ‖p.score N ζ‖ ≤ 2 * N^(600000:ℕ) * Real.exp (-N) *
          Real.exp (-π * |ζ.re| / (N+24*Real.log N))) ∧
      Small (p.diff N) (2 * N^(600024:ℕ)) := by
  obtain ⟨C,hc,hr⟩ := p.regularAt_eventually
  filter_upwards [hr,valid_range hc p.radius] with N r h
  have hb := raw_bound r h
  have hi : 0 < N := r.N_pos
  have he (x : ℝ) : p.complexDiff N ↑(Real.exp x) = (p.diff N x : ℂ) := by
    simp only [complexDiff,Complex.ofReal_exp,diff,Cloud.B_exp,Complex.ofReal_sub]
  constructor
  · intro ζ hz
    rw [score_as_trans]
    have hz' : |ζ.im| < 250001 := by linarith
    refine ⟨hb.holomorphic hz', (hb.decay hz'.le).trans ?_⟩
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · rw [← powers hi 600000, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.exp_le_exp, cutoff]
      push_cast
      linarith
    · apply Real.exp_le_exp.mpr
      have hw : π / (N+24*Real.log N) ≤ width (N+C) :=
        decay_width h.large (by
          have hu := h.denominator
          unfold cutoff at hu
          linarith)
      rw [neg_mul,neg_mul,neg_div,neg_le_neg_iff,mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  · apply (hb.small (by norm_num) he).mono
    rw [← powers hi 600024, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    have hu := h.denominator
    unfold cutoff at *
    push_cast
    linarith

/-- The residual estimate, with the decay in the real frequency retained. -/
theorem residual_upper :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : Cloud, Prepared 1000000 L P Q →
      ∃ G : ℂ → ℂ, (∀ ω : ℝ, G ω = spec (P.profile-Q.profile) ω) ∧
        ∀ ζ : ℂ, |ζ.im| ≤ 100000 → AnalyticAt ℂ G ζ ∧
          ‖G ζ‖ ≤ Real.exp (100*L - π*|ζ.re|/(6*L)) := by
  have ht : Tendsto (fun L : ℝ => 5*L) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [Prepared.envelope,eventually_ge_atTop (1:ℝ),
    ht.eventually (width_eventually (1/5) (by norm_num))] with L env hL hw P Q h
  have hb : 2*Real.exp (99*L) ≤ Real.exp (100*L) := by
    have h₂ : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    rw [show 100*L = L + 99*L by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _)
  have H := env P Q h
  refine ⟨trans (Prepared.residual P Q),Prepared.residual_spec P Q,?_⟩
  intro ζ hz
  have hz' : |ζ.im| < 100001 := by linarith
  refine ⟨H.holomorphic hz', (H.decay hz'.le).trans ?_⟩
  rw [sub_eq_add_neg,Real.exp_add]
  apply mul_le_mul hb _ (Real.exp_pos _).le (Real.exp_pos _).le
  have hw' : π / (6*L) ≤ width (5*L) := decay_width H.large (by linarith)
  rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hw' (abs_nonneg _)

/-- The actual difference in the small-frequency clause of Lemma 12. -/
theorem normalized_gap {S : Set ℂ} (p : Pattern 1000000 d)
    (hc : IsCompact S) (hs : ∀ ζ ∈ S, |ζ.im| ≤ 250000) :
    ∃ h : ℝ, 1 < h ∧ ∀ᶠ N : ℝ in atTop, ∀ ζ ∈ S,
      p.score N ζ / (tiny p.base N : ℂ) -
        p.score (h*N) ζ / (tiny p.base (h*N) : ℂ) ≠ 0 := by
  obtain ⟨h, hh, he⟩ := gate_nonzero_on_compact hc
  refine ⟨h, hh, ?_⟩
  have hev : ∀ᶠ z : ℝ × ℂ in atTop ×ˢ 𝓝ˢ S,
      p.score z.1 z.2 / (tiny p.base z.1 : ℂ) -
        p.score (h*z.1) z.2 / (tiny p.base (h*z.1) : ℂ) ≠ 0 := by
    rw [hc.prod_nhdsSet_eq_biSup]
    refine eventually_iSup.mpr fun ζ => eventually_iSup.mpr fun hz => ?_
    filter_upwards [(p.score_gap (by norm_num : (1:ℝ) ≤ 250000)
        (by norm_num) hh.le (hs ζ hz)).eventually (eventually_ne_nhds
      (show -(∫ u in (2:ℝ)..2*h, (u : ℂ)^(-Complex.I*ζ)) ≠ 0 from he ζ hz))] with z hn
    intro e
    exact hn (by rw [e, mul_zero])
  exact hev.curry.mono fun _ hw => hw.self_of_nhdsSet

#print axioms packet_upper
#print axioms residual_upper
#print axioms normalized_gap

end MMSE.Inverse.Pattern.Paper
