import HXQuad

/-! # Truncation at one neighboring Gaussian boundary -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Horizon

variable {a b c d h B C D H L T s t r x y : ℝ} {m n k j : ℕ} {f g u v : ℝ → ℝ}
  {S : Finset ℝ} {A : ℝ → ℝ → ℝ}

def edge (r d v : ℝ) := 1 + r * Real.exp (-d*v)
def slope (r d a : ℝ) (k : ℕ) (v : ℝ) := Real.exp (-a*v) / edge r d v ^ k
def binom (r d H a : ℝ) (k : ℕ) (s y : ℝ) := Q H a s y / edge r d (s*y) ^ k
def window (r d H a L : ℝ) (k : ℕ) (s : ℝ) :=
  √s * ∫ y in Ioc 0 L, binom r d H a k s y

lemma edge_one (hr : 0 ≤ r) (d v : ℝ) : 1 ≤ edge r d v :=
  le_add_of_nonneg_right (mul_nonneg hr (Real.exp_pos _).le)
lemma edge_pos (hr : 0 ≤ r) (d v : ℝ) : 0 < edge r d v :=
  zero_lt_one.trans_le (edge_one hr _ _)

lemma binom_cont (hr : 0 ≤ r) (d H a : ℝ) (k : ℕ) (s : ℝ) :
    Continuous (binom r d H a k s) := by
  exact (Q.cont _ _ _).div (by unfold edge;fun_prop) (fun x => (pow_pos (edge_pos hr _ _) k).ne')

lemma slope_cont (hr : 0 ≤ r) (d a : ℝ) (k : ℕ) : Continuous (slope r d a k) := by
  exact Continuous.div (by fun_prop) (by unfold edge;fun_prop)
    (fun x => (pow_pos (edge_pos hr _ _) k).ne')

lemma slope_bound (hr : 0 ≤ r) (d a : ℝ) (k : ℕ) (v : ℝ) :
    |slope r d a k v| ≤ Real.exp (-a*v) := by
  rw [slope,abs_of_pos (div_pos (Real.exp_pos _) (pow_pos (edge_pos hr _ _) k))]
  exact div_le_self (Real.exp_pos _).le (one_le_pow₀ (edge_one hr _ _))

lemma slope_unit (hr : 0 ≤ r) (d : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    ∀ v ≥ 0, |slope r d a k v| ≤ 1 := by
  intro v hv
  exact (slope_bound hr _ _ _ _).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hv))

lemma binom_factor (r d H a : ℝ) (k : ℕ) (s y : ℝ) :
    binom r d H a k s y = Real.exp (-s*H) * (heat s y * slope r d a k (s*y)) := by
  unfold binom Q quad heat slope
  rw [←mul_div_assoc,←mul_div_assoc,←Real.exp_add,←Real.exp_add]
  ring_nf

lemma truncated_slope (hr : 0 ≤ r) (ha : 0 < a) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (ht : T ≤ a*L) (d : ℝ) (k : ℕ) :
    Approx T (√(2*π)) (window r d H a L k) := by
  let R := slope r d a k
  have hc : ContinuousOn R (Ici 0) := (slope_cont hr _ _ _).continuousOn
  have hu : ∀ v ≥ 0, |R v| ≤ 1 := slope_unit hr _ ha.le _
  have hw : Wave (fun s => √s * ∫ y in Ioi 0, heat s y * R (s*y)) :=
    kernel_wave (C:=1) ha hc (fun v _ => by rw [one_mul]; exact slope_bound hr _ _ _ _)
  have hp := hw.term (B:=√(2*π)/2) hH (fun s h =>
    by simpa only [mul_one] using kernel_bound_half hu (zero_lt_one.trans_le h)) T
  let f := fun s => Real.exp (-s*H) * (√s * ∫ y in Ioi L, heat s y * R (s*y))
  have hf : Approx T (√(2*π)/2) f := by
    apply Approx.error (by positivity)
    intro s h
    have hs : 0 < s := by linarith
    have he : Real.exp (-s * H) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hH)
    rw [show f s = _ from rfl,abs_mul,abs_of_pos (Real.exp_pos _)]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) he)
    rw [abs_mul,abs_of_pos (Real.sqrt_pos.mpr hs),←kernel_const s hs,mul_assoc,
      ←integral_mul_const,←Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine (norm_integral_le_of_norm_le ((heat_int hs).mul_const (Real.exp (-s*T))).integrableOn
      ?_).trans ?_
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (heat_positive _ _)]
      apply mul_le_mul_of_nonneg_left _ (heat_positive _ _).le
      refine (slope_bound hr _ _ _ _).trans (Real.exp_le_exp.mpr ?_)
      have hq := ht.trans (mul_le_mul_of_nonneg_left (mem_Ioi.mp hy).le ha.le)
      nlinarith [mul_le_mul_of_nonneg_left hq hs.le]
    exact setIntegral_mono_set ((heat_int hs).mul_const _).integrableOn
      (ae_of_all _ fun y => mul_nonneg (heat_positive _ _).le (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun y h => (Ioi_subset_Ioi hL) h)
  have hg := hp.sub hf
  rw [add_halves] at hg
  apply hg.congr
  intro s h
  have hi : IntegrableOn (fun y => heat s y * R (s*y)) (Ioi 0) :=
    kernel_integrable hc hu (zero_lt_one.trans_le h)
  dsimp only [f,window,R]
  rw [split_Ioi hL hi]
  simp only [binom_factor,integral_const_mul,R]
  ring

lemma binom_step (hr : 0 ≤ r) (d H a : ℝ) (k : ℕ) (s y : ℝ) :
    binom r d H a (k+1) s y =
      binom r d H a k s y - r*binom r d H (a+d) (k+1) s y := by
  have hq : Q H (a+d) s y = Q H a s y * Real.exp (-d*(s*y)) := by
    rw [Q,Q,←Real.exp_add];unfold quad;congr 1;ring
  unfold binom
  rw [hq,pow_succ]
  have he := (edge_pos hr d (s*y)).ne'
  field_simp
  unfold edge
  ring_nf

lemma window_step (hr : 0 ≤ r) (d H a L : ℝ) (k : ℕ) (s : ℝ) :
    window r d H a L (k+1) s =
      window r d H a L k s - r*window r d H (a+d) L (k+1) s := by
  unfold window
  have hi (x : ℝ) (j : ℕ) : IntegrableOn (binom r d H x j s) (Ioc 0 L) :=
    ((binom_cont hr _ _ _ _ _).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  conv_lhs => enter [2,2,y];rw [binom_step hr]
  rw [integral_sub (hi _ _) ((hi _ _).const_mul _),integral_const_mul]
  ring

lemma window_approx (hr : 0 ≤ r) (hd : 0 < d) (hL : 0 ≤ L) (hb : 0 < b)
    (ht : T ≤ b*L) (h : ∀ y ∈ Icc 0 L, 0 ≤ quad H a y) (hp : b ≤ a+n*d) (k : ℕ) :
    Approx T ((1+r)^(k+n)*(2*√(2*π))) (window r d H a L k) := by
  have hc : 1 ≤ 1+r := le_add_of_nonneg_right hr
  have hv (l : ℕ) : 2*√(2*π) ≤ (1+r)^l*(2*√(2*π)) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc)
  induction n generalizing a k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hp
    have hH : 0 ≤ H := by simpa [quad] using h _ (left_mem_Icc.mpr hL)
    refine (truncated_slope hr (hb.trans_le hp) hL hH
      (ht.trans (mul_le_mul_of_nonneg_right hp hL)) d k).mono le_rfl ?_
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans (hv _)
  | succ n ih =>
    induction k with
    | zero =>
      apply ((quad_approx hL h T).mono le_rfl (hv (0+(n+1)))).congr
      intro s _
      simp [window,binom]
    | succ k ik =>
      have hq (y : ℝ) (hy : y ∈ Icc 0 L) : 0 ≤ quad H (a+d) y := by
        have := h y hy
        unfold quad at *
        nlinarith [mul_nonneg hd.le hy.1]
      have hk := ih hq (by push_cast at hp;linarith) (k+1)
      have hsum := ik.sub (hk.scale r)
      rw [abs_of_nonneg hr] at hsum
      have hh := hsum.congr (g:=window r d H a L (k+1))
        (fun s _ => (window_step hr _ _ _ _ _ s).symm)
      refine hh.mono le_rfl ?_
      rw [show k+1+n = k+(n+1) by omega,show k+1+(n+1) = k+(n+1)+1 by omega,
        pow_succ (1+r) (k+(n+1))]
      exact le_of_eq (by ring)
end Horizon

end MMSE
