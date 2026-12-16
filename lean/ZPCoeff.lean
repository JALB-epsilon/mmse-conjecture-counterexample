import ZSetup
import Mathlib.Analysis.Complex.Liouville

/-! # Taylor coefficients in the variance parameter -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Primitive

def coeff (f : ℂ → ℂ) (w : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f w

@[simp] lemma coeff_zero (f : ℂ → ℂ) (w : ℂ) : coeff f w 0 = f w := by
  simp [coeff]

lemma coeff_bound {f : ℂ → ℂ} {w : ℂ} {d C : ℝ} (hd : 0 < d)
    (hf : DifferentiableOn ℂ f (closedBall w d))
    (hb : ∀ z ∈ closedBall w d, ‖f z‖ ≤ C) (n : ℕ) :
    ‖coeff f w n‖ ≤ C / d ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hd
    (hf.diffContOnCl_ball (Subset.refl _)) (fun z hz => hb z (sphere_subset_closedBall hz))
  rw [coeff, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  rwa [← mul_div_assoc]

lemma coeff_sum {f : ℂ → ℂ} {w z : ℂ} {d : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall w d)) (hz : z ∈ ball w d) :
    HasSum (fun n => coeff f w n * (z - w)^n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hz).congr_fun
    (fun n => ?_)
  simp only [coeff, smul_eq_mul]
  ring

variable {F : ℂ → ℂ → ℂ} {w s : ℂ}

def layer (F : ℂ → ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ := coeff (fun s => F s z) 0 n

private lemma partial_analytic (n : ℕ) (p : ℂ × ℂ)
    (ha : AnalyticAt ℂ (Function.uncurry F) p) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => iteratedDeriv n (fun u => F u q.2) q.1) p := by
  induction n generalizing p with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ha
  | succ n ih =>
    let f := fun q : ℂ × ℂ => iteratedDeriv n (fun u => F u q.2) q.1
    let L := ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)
    have h : AnalyticAt ℂ f p := ih p ha
    refine ((L.analyticAt _).comp' h.fderiv).congr ?_
    filter_upwards [h.eventually_analyticAt] with q hq
    have hq' : HasDerivAt (fun u => (u, q.2)) ((1,0) : ℂ × ℂ) q.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    rw [iteratedDeriv_succ]
    exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hq').deriv.symm

lemma layer_analytic (ha : AnalyticAt ℂ (Function.uncurry F) (0,w)) (n : ℕ) :
    AnalyticAt ℂ (layer F n) w := by
  have h : AnalyticAt ℂ (fun z : ℂ => ((0:ℂ),z)) w :=
    analyticAt_const.prod analyticAt_id
  exact analyticAt_const.mul ((partial_analytic n _ ha).comp' h)

lemma layer_even (he : ∀ s z, F s (-z) = F s z) (n : ℕ) (z : ℂ) :
    layer F n (-z) = layer F n z := by
  simp only [layer, he]

def Disk (F : ℂ → ℂ → ℂ) (V : Set ℂ) (d C : ℝ) : Prop :=
  ∀ z ∈ V, ∀ s ∈ closedBall (0:ℂ) d, AnalyticAt ℂ (Function.uncurry F) (s,z) ∧ ‖F s z‖ ≤ C

lemma local_disk (ha : AnalyticAt ℂ (Function.uncurry F) (0,w)) :
    ∃ d > 0, ∃ C > 0, Disk F (closedBall w d) d C := by
  obtain ⟨d, hd, h⟩ := nhds_basis_closedBall.mem_iff.mp ha.eventually_analyticAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall ((0,w) : ℂ × ℂ) d).exists_bound_of_continuousOn
    (f := Function.uncurry F) (fun _ hp => (show AnalyticAt ℂ _ _ from h hp).continuousAt.continuousWithinAt)
  refine ⟨d, hd, max 1 C, by positivity, fun z hz s hs => ?_⟩
  have hp : (s,z) ∈ closedBall ((0,w) : ℂ × ℂ) d := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (mem_closedBall.mp hs) (mem_closedBall.mp hz)
  exact ⟨h hp, (hC _ hp).trans (le_max_right _ _)⟩

lemma compact_disk {V : Set ℂ} (hc : IsCompact V)
    (ha : ∀ w ∈ V, AnalyticAt ℂ (Function.uncurry F) (0,w)) :
    ∃ d > 0, ∃ C > 0, Disk F V d C := by
  refine hc.induction_on (p := fun V => ∃ d > 0, ∃ C > 0, Disk F V d C)
    ⟨1,one_pos,1,one_pos,by simp [Disk]⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨d,hd,C,hC,H⟩
    exact ⟨d,hd,C,hC,fun z hz => H z (h hz)⟩
  · rintro _ _ ⟨d,hd,C,hC,H⟩ ⟨e,he,D,hD,G⟩
    refine ⟨min d e, lt_min hd he, max C D, by positivity, fun z hz s hs => ?_⟩
    rcases hz with hz | hz
    · exact (H z hz s (closedBall_subset_closedBall (min_le_left _ _) hs)).imp_right
        (fun h => h.trans (le_max_left _ _))
    · exact (G z hz s (closedBall_subset_closedBall (min_le_right _ _) hs)).imp_right
        (fun h => h.trans (le_max_right _ _))
  · intro w hw
    obtain ⟨d,hd,C,hC,H⟩ := local_disk (ha w hw)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hd), d,hd,C,hC,H⟩

variable {V : Set ℂ} {d C : ℝ} {z : ℂ}

lemma Disk.diff (h : Disk F V d C) (hz : z ∈ V) :
    DifferentiableOn ℂ (fun s => F s z) (closedBall (0:ℂ) d) := by
  intro s hs
  have hx : AnalyticAt ℂ (fun u : ℂ => (u,z)) s := analyticAt_id.prod analyticAt_const
  exact ((h z hz s hs).1.comp' (f := fun u => (u,z)) hx).differentiableAt.differentiableWithinAt

lemma Disk.bound (h : Disk F V d C) (hd : 0 < d) (hz : z ∈ V) (n : ℕ) :
    ‖layer F n z‖ ≤ C * (d⁻¹)^n := by
  rw [inv_pow, ← div_eq_mul_inv]
  exact coeff_bound hd (h.diff hz) (fun u hu => (h z hz u hu).2) n

/-- The Taylor series after removing the first n powers of s. -/
def tail (F : ℂ → ℂ → ℂ) (n : ℕ) (s z : ℂ) : ℂ :=
  ∑' j : ℕ, layer F (n+j) z * s^j

private lemma half_sum (D : ℝ) :
    HasSum (fun j : ℕ => D * (1/2 : ℝ)^j) (D * 2) := by
  have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left D
  rwa [show (1 - (1/2:ℝ))⁻¹ = 2 by norm_num] at h

private lemma Disk.term_bound (h : Disk F V d C) (hd : 0 < d) (hC : 0 < C)
    (hs : ‖s‖ ≤ d/2) (hz : z ∈ V) (n j : ℕ) :
    ‖layer F (n+j) z * s^j‖ ≤ (C * (d⁻¹)^n) * (1/2 : ℝ)^j := by
  rw [norm_mul, norm_pow]
  calc
    _ ≤ C * (d⁻¹)^(n+j) * (d/2)^j :=
      mul_le_mul (h.bound hd hz _) (pow_le_pow_left₀ (norm_nonneg _) hs j)
        (by positivity) (by positivity)
    _ = _ := by
      rw [pow_add, ← mul_assoc, mul_assoc, ← mul_pow, inv_mul_eq_div]
      congr 2
      field_simp

lemma Disk.tail_bound (h : Disk F V d C) (hd : 0 < d) (hC : 0 < C)
    (hs : ‖s‖ ≤ d/2) (hz : z ∈ V) (n : ℕ) :
    ‖tail F n s z‖ ≤ 2 * C * (d⁻¹)^n := by
  have hM := half_sum (C * (d⁻¹)^n)
  have hD := h.term_bound hd hC hs hz n
  rw [show 2 * C * (d⁻¹)^n = C * (d⁻¹)^n * 2 by ring]
  exact (Summable.of_norm_bounded hM.summable hD).hasSum.norm_le_of_bounded hM hD

lemma Disk.tail_eq (h : Disk F V d C) (hd : 0 < d) (hC : 0 < C)
    (hs : ‖s‖ ≤ d/2) (hz : z ∈ V) (n : ℕ) :
    tail F n s z = layer F n z + s * tail F (n+1) s z := by
  have hM := half_sum (C * (d⁻¹)^n)
  have hD := h.term_bound hd hC hs hz n
  unfold tail
  rw [(Summable.of_norm_bounded hM.summable hD).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.add_zero, pow_zero, mul_one]
  congr 1
  apply tsum_congr
  intro j
  rw [show n + (j + 1) = n + 1 + j by omega, pow_succ]
  ring

lemma Disk.tail_zero (h : Disk F V d C) (hd : 0 < d)
    (hs : ‖s‖ ≤ d/2) (hz : z ∈ V) : tail F 0 s z = F s z := by
  have hs' : s ∈ ball (0:ℂ) d := mem_ball_zero_iff.mpr (by linarith)
  simpa only [tail, layer, Nat.zero_add, sub_zero] using (coeff_sum (h.diff hz) hs').tsum_eq

lemma Disk.tail_cont (h : Disk F V d C) (hd : 0 < d) (hC : 0 < C) (n : ℕ) :
    ContinuousOn (Function.uncurry (tail F n)) (closedBall (0:ℂ) (d/2) ×ˢ V) := by
  refine continuousOn_tsum
    (f := fun j (p : ℂ × ℂ) => layer F (n+j) p.2 * p.1^j) ?_
    (half_sum (C * (d⁻¹)^n)).summable ?_
  · intro j p hp
    have ha := (h _ hp.2 _ (mem_closedBall_self hd.le)).1
    exact (((layer_analytic ha _).continuousAt.comp continuousAt_snd).mul
      (continuousAt_fst.pow j)).continuousWithinAt
  · intro j p hp
    exact h.term_bound hd hC (mem_closedBall_zero_iff.mp hp.1) hp.2 n j

end Primitive

end Low

end MMSE
