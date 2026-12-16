import MThreshold
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Recovering the cosine sum at a common gap -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

namespace Mixture
variable (P : Mixture ι)

def sectionSum (s d t : ℝ) := ∑' i, P.w i*primitive d (P.r i) s t
def oscillation (t : ℝ) := ∑' i, P.w i*Real.cos (P.r i*t)

lemma oscillation_sum (t : ℝ) : Summable fun i => P.w i*Real.cos (P.r i*t) :=
  P.weighted (b:=1) fun i => by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _

lemma section_deriv (hs : 0 < s) (d t : ℝ) :
    HasDerivAt (P.sectionSum s d)
      ((2*Real.exp (-s*level d t)*kappa (t/d))*P.oscillation (t/d)) t := by
  have he : (2*Real.exp (-s*level d t)*kappa (t/d))*P.oscillation (t/d) =
      ∑' i, P.w i*(2*spec d (P.r i) s t) := by
    rw [oscillation,←tsum_mul_left]
    apply tsum_congr
    intro i
    unfold spec wave
    ring
  rw [he]
  refine hasDerivAt_tsum (g:=fun i v => P.w i*primitive d (P.r i) s v)
    (g':=fun i v => P.w i*(2*spec d (P.r i) s v)) (y₀:=0)
    (P.summable.mul_right (2*kappa 0)) (fun i v => (primitive_deriv _ _ _ _).const_mul _)
    (fun i v => ?_) ?_ t
  · simp only [norm_mul,Real.norm_eq_abs (P.w i),abs_of_pos (P.w_pos i),Real.norm_ofNat]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (spec_small hs _ _ _) (by norm_num)) (P.w_pos i).le
  simp [primitive]

variable {P} {Q : Mixture κ}
lemma as_cumulative (ha : ∀ i, P.a i = d) (s : ℝ) (hu : 0 ≤ u) :
    P.sectionSum s d u = P.cumulative s (level d u) := by
  simp only [sectionSum,cumulative,ha,partial_eq,level,radius_start _ hu]

lemma freq_equal (hs : 0 < s) (he : ∀ x < T, P.cumulative s x = Q.cumulative s x)
    (ha : ∀ i, P.a i = d) (hb : ∀ j, Q.a j = d) (ht : 0 < t)
    (hl : level d t < T) (hk : 0 < kappa (t/d)) :
    P.oscillation (t/d) = Q.oscillation (t/d) := by
  have hf : P.sectionSum s d =ᶠ[𝓝 t] Q.sectionSum s d := by
    filter_upwards [lt_mem_nhds ht,(level_cont d).continuousAt.eventually
      (gt_mem_nhds hl)] with u hu hv
    rw [as_cumulative ha _ (le_of_lt hu),as_cumulative hb _ (le_of_lt hu),he _ hv]
  apply mul_left_cancel₀ (show 2*Real.exp (-s*level d t)*kappa (t/d) ≠ 0 by positivity)
  exact ((P.section_deriv hs d t).congr_of_eventuallyEq hf.symm).unique (Q.section_deriv hs d t)

lemma local_freq (hs : 0 < s) (he : ∀ x < T, P.cumulative s x = Q.cumulative s x)
    (ha : ∀ i, P.a i = d) (hb : ∀ j, Q.a j = d) (hd : 0 < d) (hr : rate d < T) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), P.oscillation t = Q.oscillation t := by
  have hh : Continuous (fun t => level d (t*d)) := (level_cont d).comp (by fun_prop)
  have hx : level d (0*d) < T := by simpa [level] using hr
  filter_upwards [self_mem_nhdsWithin, (hh.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
    (gt_mem_nhds hx), kappa_cont.continuousWithinAt.eventually (lt_mem_nhds kappa_pos)]
    with t ht hl hk
  have h0 : t*d/d = t := mul_div_cancel_right₀ _ hd.ne'
  rw [←h0]
  exact freq_equal hs he ha hb (mul_pos ht hd) hl (by rw [h0];exact hk)

end Mixture


end MMSE
