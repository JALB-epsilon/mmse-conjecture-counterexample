import MStrip
import MFiniteSpectrum

/-! # A countable binary spectrum at one distance -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b d δ s t r x y z h T C : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Edge

namespace Mixture
variable (P : Mixture ι) [Countable ι]

def soundAt (a t : ℝ) := P.oscillation (t/a)

omit [Countable ι] in
lemma sound_cont (hp : P.Strip) (a : ℝ) : Continuous (P.soundAt a) :=
  (continuous_iff_continuousAt.mpr fun t => (P.analytic hp t (mem_univ _)).continuousAt).comp
    (continuous_id.div_const a)

omit [Countable ι] in
lemma sound_bound (t : ℝ) : |P.oscillation t| ≤ ∑' i, P.w i := by
  rw [oscillation,←Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (P.oscillation_sum t).norm).trans ?_
  apply (P.oscillation_sum t).norm.tsum_le_tsum _ P.summable
  intro i
  rw [norm_mul,Real.norm_of_nonneg (P.w_pos i).le,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (P.w_pos i).le (Real.abs_cos_le_one _)

omit [Countable ι] in
lemma warm_int (hp : P.Strip) (a : ℝ) (hs : 0 < s) :
    Integrable (warm (weightedWave a (P.soundAt a)) s) := by
  have hm : Continuous (weightedWave a (P.soundAt a)) :=
    (kappa_cont.comp (continuous_id.div_const a)).mul (P.sound_cont hp a)
  refine ((heat_int hs).mul_const (kappa 0 * ∑' i, P.w i)).mono'
    ((heat_int hs).aestronglyMeasurable.mul hm.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs,warm,abs_mul,abs_of_pos (heat_positive _ _),weightedWave,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (kappa_bound _) (P.sound_bound _)
    (abs_nonneg _) kappa_pos.le) (heat_positive _ _).le

lemma value_at (ha : ∀ i, P.a i = a) (hs : 0 < s) :
    P.value s = Real.exp (-s*rate a)*∫ t, warm (weightedWave a (P.soundAt a)) s t := by
  let B (i : ι) (t : ℝ) := P.w i*(heat s t*kappa 0)
  let F (i : ι) (t : ℝ) := P.w i*spec a (P.r i) s t
  let G t := Real.exp (-s*rate a)*warm (weightedWave a (P.soundAt a)) s t
  have hi : Integrable fun t => ∑' i, B i t := by
    simp only [B,tsum_mul_right]
    exact ((heat_int hs).mul_const _).const_mul _
  have hl (t : ℝ) : HasSum (fun i => F i t) (G t) := by
    have hw := (((P.oscillation_sum (t/a)).hasSum.mul_left (kappa (t/a))).mul_left
        (heat s t)).mul_left (Real.exp (-s*rate a))
    convert hw using 1
    ext i
    simp only [F,spec_factor]
    ring
  have ht := hasSum_integral_of_dominated_convergence (F:=F) B
    (fun i => ((spec_int hs a (P.r i)).const_mul _).aestronglyMeasurable)
    (fun i => ae_of_all _ fun t => by
      simp only [F,B,norm_mul,Real.norm_of_nonneg (P.w_pos i).le,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (spec_bound hs a _ _) (P.w_pos i).le)
    (ae_of_all _ fun t => P.summable.mul_right _) hi (ae_of_all _ hl)
  simpa only [value,ha,G,F,integral_const_mul,transform] using ht.tsum_eq

end Mixture



namespace Mixture
variable {P : Mixture ι} {Q : Mixture κ} [Countable ι] [Countable κ]

omit [Countable ι] in
lemma analytic_sound (P : Mixture ι) (hp : P.Strip) (a : ℝ) :
    AnalyticOnNhd ℝ (P.soundAt a) univ := by
  intro t _
  exact (P.analytic hp (t/a) (mem_univ _)).comp_of_eq
    (show AnalyticAt ℝ (fun u : ℝ => u/a) t from analyticAt_id.div_const) rfl

theorem oscillation_eq (hp : P.Strip) (hq : Q.Strip) (hP : ∀ i, P.a i = a)
    (hQ : ∀ i, Q.a i = a) (ha : 0 < a)
    (h : closeExp P.value Q.value T) (ht : rate a < T) :
    P.oscillation = Q.oscillation := by
  obtain ⟨C,_,he⟩ := h
  let F := P.soundAt a - Q.soundAt a
  have ap := P.analytic_sound hp a
  have aq := Q.analytic_sound hq a
  have h0 : AnalyticAt ℝ F 0 := (ap _ (mem_univ _)).sub (aq _ (mem_univ _))
  have hev (t) : F (-t) = F t := by simp only [F,soundAt,Pi.sub_apply,neg_div,neg]
  have hm (s) : warm (weightedWave a F) s =
      warm (weightedWave a (P.soundAt a)) s - warm (weightedWave a (Q.soundAt a)) s := by
    ext t
    simp only [F,warm,weightedWave,Pi.sub_apply,mul_sub]
  have hi (s) (hs : 0 < s) : Integrable (warm (weightedWave a F) s) := by
    rw [hm]
    exact (P.warm_int hp a hs).sub (Q.warm_int hq a hs)
  have hu : ∃ᶠ s : ℝ in atTop, |∫ t, warm (weightedWave a F) s t| ≤ C*Real.exp (-s*(T-rate a)) := by
    apply (he.and_eventually (eventually_gt_atTop 0)).mono
    rintro s ⟨h1,hs⟩
    rw [P.value_at hP hs,Q.value_at hQ hs,←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at h1
    rw [hm,integral_sub' (P.warm_int hp a hs) (Q.warm_int hq a hs)]
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-s*rate a))
    rwa [mul_left_comm (Real.exp _),←Real.exp_add,show -s*rate a+-s*(T-rate a) = -s*T by ring]
  have hg : P.soundAt a =ᶠ[𝓝 0] Q.soundAt a :=
    (analytic_test (sub_pos.mpr ht) h0 hev hi hu).mono fun t h => sub_eq_zero.mp h
  have heq := ap.eq_of_eventuallyEq aq hg
  funext t
  simpa only [soundAt,mul_div_cancel_right₀ _ ha.ne'] using congrFun heq (t*a)

end Mixture
end MMSE
