import HXApprox

/-! # First surviving exponential rate of a sequence of finite approximations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Horizon

variable {a b c d h B C D H L T s t r x y : ℝ} {m n k j : ℕ} {f g u v : ℝ → ℝ}
  {S : Finset ℝ} {A : ℝ → ℝ → ℝ}

def magnify (j : ℕ) (H s : ℝ) := (√s)^j * Real.exp (s*H)

lemma magnify_pos (j : ℕ) (H : ℝ) (hs : 0 < s) : 0 < magnify j H s := by
  unfold magnify
  positivity

lemma lower_scale (h : H < T) (j : ℕ) :
    Tendsto (fun s : ℝ => magnify j H s * Real.exp (-s*T)) atTop (𝓝 0) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((j:ℝ)/2) _ (sub_pos.mpr h)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [magnify,mul_assoc,←Real.exp_add,show (j:ℝ)/2 = (1/2)*j by ring,
    Real.rpow_mul hs.le,← Real.sqrt_eq_rpow,Real.rpow_natCast]
  ring_nf

lemma at_faster (h : H < T) (j : ℕ) (hf : ∀ s ≥ 1, |f s| ≤ B*Real.exp (-s*T)) :
    Tendsto (fun s => magnify j H s * f s) atTop (𝓝 0) := by
  have ht := (lower_scale h j).const_mul B
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  have hp := magnify_pos j H (show 0 < s by linarith)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hf _ hs) hp.le

lemma term_bound (hs : 1 ≤ s) (h : T ≤ H) :
    |term A s H| ≤ |A H s| * Real.exp (-s*T) := by
  rw [term,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (by linarith))) (abs_nonneg _)

lemma at_height (hf : Wave (A H)) (hn : ¬ ∀ s ≥ 1, A H s = 0) :
    Leading (fun s => term A s H) H := by
  obtain ⟨j,hj,c,hc,ht⟩ := hf.leading hn
  refine ⟨j,hj,c,hc,ht.congr fun s => ?_⟩
  dsimp only [term]
  rw [mul_zero,Real.exp_zero,mul_one,mul_assoc,←mul_assoc (Real.exp _),←Real.exp_add,
    show s*H + -s*H = 0 by ring,Real.exp_zero,one_mul]

lemma leading_of_min (hw : ∀ h ∈ S, 0 ≤ h ∧ Wave (A h))
    (hs : ∀ s ≥ 1, ∑ h ∈ S, |A h s| ≤ B)
    (he : ∀ s ≥ 1, |f s - ∑ h ∈ S, term A s h| ≤ B * Real.exp (-s*T))
    (hh : H ∈ S) (ht : H < T) (hn : ¬ ∀ s ≥ 1, A H s = 0)
    (hm : ∀ h ∈ S, h < H → ∀ s ≥ 1, A h s = 0) :
    Leading f H := by
  obtain ⟨j,hj,c,hc,hlim⟩ := at_height (hw H hh).2 hn
  have hsum : Tendsto (fun s => ∑ h ∈ S.erase H, magnify j H s * term A s h) atTop
      (𝓝 0) := by
    rw [← Finset.sum_const_zero (s:=S.erase H) (M:=ℝ)]
    apply tendsto_finset_sum
    intro h hx
    obtain ⟨hne,hS⟩ := Finset.mem_erase.mp hx
    rcases lt_or_gt_of_ne hne with ha|ha
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1:ℝ)] with s h1
      rw [term,hm h hS ha s h1,mul_zero,mul_zero]
    apply at_faster (B:=B) ha
    intro s h1
    have hb := (Finset.single_le_sum (f:=fun h => |A h s|)
      (fun i _ => abs_nonneg _) hS).trans (hs s h1)
    exact (term_bound h1 le_rfl).trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  have he' := at_faster ht j he
  have hl := (hlim.add hsum).add he'
  rw [add_zero,add_zero] at hl
  refine ⟨j,hj,c,hc,hl.congr fun s => ?_⟩
  dsimp only
  unfold magnify
  rw [←Finset.mul_sum,←mul_add,Finset.add_sum_erase _ _ hh]
  ring

lemma Approx.dichotomy (h : Approx T B f) :
    (∃ H, 0 ≤ H ∧ Leading f H) ∨ (∀ s ≥ 1, |f s| ≤ 2*B*Real.exp (-s*T)) := by
  classical
  obtain ⟨S,A,hw,hs,he⟩ := h
  let U := S.filter fun H => H < T ∧ ¬ ∀ s ≥ 1, A H s = 0
  by_cases hu : U.Nonempty
  · obtain ⟨H,hH,hmin⟩ := U.exists_min_image id hu
    obtain ⟨hh,ht,hn⟩ := Finset.mem_filter.mp hH
    refine .inl ⟨H,(hw H hh).1,leading_of_min hw hs he hh ht hn ?_⟩
    intro a ha hal
    by_contra hv
    exact hal.not_ge (hmin a (Finset.mem_filter.mpr ⟨ha,hal.trans ht,hv⟩))
  right
  intro s h1
  have hh : |∑ H ∈ S, term A s H| ≤ B*Real.exp (-s*T) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (hs s h1) (Real.exp_pos (-s*T)).le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    rcases le_or_gt T a with h|h
    · exact term_bound h1 h
    have hz : ∀ s ≥ 1, A a s = 0 :=
      by_contra fun hn => hu ⟨a,Finset.mem_filter.mpr ⟨ha,h,hn⟩⟩
    simp [term,hz _ h1]
  have hb := add_le_add (he s h1) hh
  have ht := (abs_add_le _ _).trans hb
  rwa [sub_add_cancel,←two_mul,←mul_assoc] at ht

theorem Expand.alternative (hf : Expand f) :
    (∀ᶠ s : ℝ in atTop, f s = 0) ∨ ∃ H, 0 ≤ H ∧ Leading f H := by
  by_cases hl : ∃ H, 0 ≤ H ∧ Leading f H
  · exact .inr hl
  obtain ⟨d,hd,C,hc,h⟩ := hf
  have hC : 0 < C := by linarith
  left
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (Real.log C / d)]
    with s hs hs'
  have hp : C * Real.exp (-s*d) < 1 := by
    conv_lhs => lhs; rw [←Real.exp_log hC]
    rw [←Real.exp_add,Real.exp_lt_one_iff]
    linarith [(div_lt_iff₀ hd).mp hs']
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp).const_mul (2*C)
  rw [mul_zero] at ht
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto ht (Eventually.of_forall fun m => ?_)
  have hh := ((h m).dichotomy.resolve_left hl) s hs
  rw [mul_pow,←Real.exp_nat_mul,show (m:ℝ)*(-s*d) = -s*(m*d) by ring]
  exact hh.trans_eq (by ring)
end Horizon

end MMSE
