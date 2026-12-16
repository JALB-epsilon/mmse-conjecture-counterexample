import UJJets

/-! # Uniform negativity of the normalized phase -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

abbrev Pair := ℂ × ℂ

def origin : Pair := (0, -I / π)

def factor (w : Pair) (r : ℝ) := 1 + w.1 * L (diag r)

def damp (w : Pair) (r : ℝ) := Complex.exp (-(diag r)^2 * w.1 / (4 * factor w r))

def phase (w : Pair) (r : ℝ) :=
  J r * w.2 * logSlope (w.1 * L (diag r))

@[simp] lemma factor_origin (r : ℝ) : factor origin r = 1 := by simp [factor,origin]

@[simp] lemma damp_origin (r : ℝ) : damp origin r = 1 := by simp [damp,origin]

lemma phase_origin (r : ℝ) : phase origin r = J r * (-I) / π := by
  rw [phase,origin]
  simp only [zero_mul,logSlope_zero,mul_one,mul_div_assoc]

lemma phase_origin_re (r : ℝ) : (phase origin r).re = (J r).im / π := by
  rw [phase_origin,Complex.div_ofReal_re,mul_neg,Complex.neg_re,Complex.mul_I_re,neg_neg]

@[simp] lemma phase_zero : phase origin 0 = -1/π := by
  rw [phase_origin,J_zero,neg_mul_neg,Complex.I_mul_I]

variable {r : ℝ}

lemma term_cont (hr : 0 ≤ r) :
    ContinuousAt (fun p : Pair × ℝ => p.1.1 * L (diag p.2)) (origin,r) :=
  (continuous_fst.comp continuous_fst).continuousAt.mul
    ((L_diff (diag_good hr)).continuousAt.comp (x:=(origin,r)) (f:=fun p : Pair × ℝ => diag p.2)
      (diag_cont.comp continuous_snd).continuousAt)

lemma factor_cont (hr : 0 ≤ r) :
    ContinuousAt (fun p : Pair × ℝ => factor p.1 p.2) (origin,r) :=
  continuousAt_const.add (term_cont hr)

lemma damp_cont (hr : 0 ≤ r) :
    ContinuousAt (fun p : Pair × ℝ => damp p.1 p.2) (origin,r) := by
  have hd := ((diag_cont.comp continuous_snd).continuousAt (x:=(origin,r))).pow 2
  exact ((hd.neg.mul (continuous_fst.comp continuous_fst).continuousAt).div
    (continuousAt_const.mul (factor_cont hr)) (by norm_num)).cexp

lemma phase_cont (hr : 0 ≤ r) :
    ContinuousAt (fun p : Pair × ℝ => phase p.1 p.2) (origin,r) := by
  have hL : ContinuousAt logSlope (origin.1 * L (diag r)) := by
    simp only [origin,zero_mul]; exact logSlope_cont
  have h₁ : ContinuousAt (fun p : Pair × ℝ => J p.2) (origin,r) :=
    (J_cont hr).comp (x:=(origin,r)) (f:=Prod.snd) continuous_snd.continuousAt
  have h₂ : ContinuousAt (fun p : Pair × ℝ => p.1.2) (origin,r) := by fun_prop
  have h₃ : ContinuousAt (fun p : Pair × ℝ => logSlope (p.1.1 * L (diag p.2))) (origin,r) :=
    hL.comp (x:=(origin,r)) (f:=fun p : Pair × ℝ => p.1.1 * L (diag p.2)) (term_cont hr)
  exact (h₁.mul h₂).mul h₃

def Steep (δ : ℝ) (w : Pair) :=
  ∀ r ∈ Icc 0 span, (phase w r).re < -δ ∧ 0 < (factor w r).re ∧ ‖damp w r‖ < 2

private lemma steep_margin :
    ∃ δ > 0, ∀ r ∈ Icc 0 span, (phase origin r).re < -δ := by
  have hc : ContinuousOn (fun r => -(phase origin r).re) (Icc 0 span) := by
    intro r hr
    simp_rw [phase_origin_re]
    exact ((Complex.continuous_im.continuousAt.comp (J_cont hr.1)).div_const π).neg.continuousWithinAt
  obtain ⟨ε,hε,hb⟩ := isCompact_Icc.exists_forall_le' hc (a:=0)
    (fun r hr => by
      rw [phase_origin_re,neg_pos]
      exact div_neg_of_neg_of_pos (J_neg hr.1) Real.pi_pos)
  exact ⟨ε/2,by positivity,fun r hr => by linarith [hb r hr]⟩

private lemma steep_event {δ : ℝ} (hr : 0 ≤ r) (h : (phase origin r).re < -δ) :
    ∀ᶠ p : Pair × ℝ in 𝓝 (origin,r), (phase p.1 p.2).re < -δ ∧
      0 < (factor p.1 p.2).re ∧ ‖damp p.1 p.2‖ < 2 := by
  have h₁ : ContinuousAt (fun p : Pair × ℝ => (phase p.1 p.2).re) (origin,r) :=
    Complex.continuous_re.continuousAt.comp (phase_cont hr)
  have h₂ : ContinuousAt (fun p : Pair × ℝ => (factor p.1 p.2).re) (origin,r) :=
    Complex.continuous_re.continuousAt.comp (factor_cont hr)
  have h₃ : ContinuousAt (fun p : Pair × ℝ => ‖damp p.1 p.2‖) (origin,r) :=
    (damp_cont hr).norm
  apply Filter.Eventually.and
  · exact h₁.eventually_lt continuousAt_const h
  apply Filter.Eventually.and
  · exact continuousAt_const.eventually_lt h₂ (show 0 < (factor origin r).re by simp)
  · exact h₃.eventually_lt continuousAt_const (show ‖damp origin r‖ < 2 by norm_num)

lemma tube {P : Pair → ℝ → Prop}
    (h : ∀ r ∈ Icc 0 span, ∀ᶠ p : Pair × ℝ in 𝓝 (origin,r), P p.1 p.2) :
    ∀ᶠ w in 𝓝 origin, ∀ r ∈ Icc 0 span, P w r := by
  let S : Set (Pair × ℝ) := {p | P p.1 p.2}
  have hi : ({origin} : Set Pair) ×ˢ Icc 0 span ⊆ interior S := by
    rintro ⟨w,r⟩ ⟨hw,hr⟩
    have he : w = origin := hw
    subst w
    exact mem_interior_iff_mem_nhds.mpr (h r hr)
  obtain ⟨U,V,hu,_,ho,hv,hs⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hi
  filter_upwards [hu.eventually_mem (ho (mem_singleton origin))] with w hw r hr
  exact interior_subset (s:=S) (hs (show (w,r) ∈ U ×ˢ V from ⟨hw,hv hr⟩))

theorem steep_near : ∃ δ > 0, ∀ᶠ w in 𝓝 origin, Steep δ w := by
  obtain ⟨δ,hδ,h⟩ := steep_margin
  refine ⟨δ,hδ,?_⟩
  unfold Steep
  apply tube
  exact fun r hr => steep_event hr.1 (h r hr)

end MMSE.Inverse.Mellin
