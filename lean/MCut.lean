import MAction

/-! # Recovering cumulative spectral integrals below the error rate -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

def cut (c : ℝ) (n : ℕ) : Test :=
  ⟨fun z => min 1 (max 0 (n*(z.val-c))),by fun_prop⟩

lemma cut_zero {z : I} (hz : z.val ≤ c) (n : ℕ) : cut c n z = 0 := by
  have h : (n:ℝ)*(z.val-c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hz)
  simp only [cut,ContinuousMap.coe_mk,max_eq_left h,min_eq_right zero_le_one]

lemma cut_one {z : I} (hz : c < z.val) : ∀ᶠ n in atTop, cut c n z = 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (1/(z.val-c)))] with n hn
  have h : 1 ≤ (n:ℝ)*(z.val-c) := (div_le_iff₀ (sub_pos.mpr hz)).mp hn
  exact min_eq_left (h.trans (le_max_right _ _))

lemma cut_norm (c : ℝ) (n : ℕ) : ‖cut c n‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro z
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min (by norm_num) ((by norm_num : (-1:ℝ) ≤ 0).trans
    (le_max_left _ _)),min_le_left _ _⟩

def band (a x : ℝ) : Set ℝ := {t | level a t < x}
def partialSpec (a r s x : ℝ) := ∫ t in band a x, spec a r s t

lemma band_meas (a x : ℝ) : MeasurableSet (band a x) :=
  (isOpen_lt (level_cont _) continuous_const).measurableSet

lemma readout_cut (hs : 0 < s) (hh : 0 < h) (a r x : ℝ) :
    Tendsto (fun n => readout hh a r s (cut (Real.exp (-h*x)) n)) atTop
      (𝓝 (partialSpec a r s x)) := by
  rw [partialSpec,←integral_indicator (band_meas _ _)]
  refine tendsto_integral_of_dominated_convergence (F:=fun n t => spec a r s t*
    cut (Real.exp (-h*x)) n (node hh a t)) (fun t => |spec a r s t|)
    (fun _ => (readout_int hs hh _ _ _).aestronglyMeasurable)
    (spec_int hs a r).abs (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
  · rw [norm_mul,Real.norm_eq_abs (spec _ _ _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((ContinuousMap.norm_coe_le_norm _ _).trans
      (cut_norm _ _))
  have ht : Real.exp (-h*x) < (node hh a t).val ↔ t ∈ band a x := by
    change Real.exp (-h*x) < Real.exp (-h*level a t) ↔ level a t < x
    rw [Real.exp_lt_exp,neg_mul,neg_mul,neg_lt_neg_iff,mul_lt_mul_iff_right₀ hh]
  apply tendsto_const_nhds.congr'
  by_cases hb : t ∈ band a x
  · filter_upwards [cut_one (ht.mpr hb)] with n hn
    rw [hn,mul_one,indicator_of_mem hb]
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [cut_zero (le_of_not_gt (mt ht.mp hb)),mul_zero,indicator_of_notMem hb]

namespace Mixture
variable (P : Mixture ι)
def cumulative (s x : ℝ) := ∑' i, P.w i*partialSpec (P.a i) (P.r i) s x

lemma limit_cut (hs : 0 < s) (hh : 0 < h) (x : ℝ) :
    Tendsto (fun n => P.action hs hh (cut (Real.exp (-h*x)) n)) atTop (𝓝 (P.cumulative s x)) := by
  simp only [action_apply,cumulative]
  apply tendsto_tsum_of_dominated_convergence (P.summable.mul_right (normCap s))
    (fun i => (readout_cut hs hh _ _ x).const_mul (P.w i))
  refine Eventually.of_forall fun n i => ?_
  rw [norm_mul,Real.norm_eq_abs (P.w i),abs_of_pos (P.w_pos i)]
  exact mul_le_mul_of_nonneg_left ((readout_bound hs hh _ _ _).trans
    (mul_le_of_le_one_right (normCap_nonneg s) (cut_norm _ _))) (P.w_pos i).le

variable {P} {Q : Mixture κ}

theorem recover_below (hh : 0 < h) (hs : 0 < s) (hc : 0 ≤ C)
    (hb : ∀ n : ℕ, |P.value (s+h*n)-Q.value (s+h*n)| ≤ C*Real.exp (-h*T)^n)
    (hx : x < T) : P.cumulative s x = Q.cumulative s x := by
  obtain ⟨H,hH,he⟩ := large_stride hh hs hc hb hx
  refine tendsto_nhds_unique ((P.limit_cut hs hH x).congr' ?_) (Q.limit_cut hs hH x)
  exact Eventually.of_forall fun n => he _ (fun _ hz => cut_zero hz n)

end Mixture


end MMSE
