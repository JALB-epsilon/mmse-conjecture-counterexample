import ZPContour

/-! # A Gaussian integral on a finite segment -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Low

namespace Truncation

open Metric Primitive
variable {l : Filter ℝ} {F : ℂ → ℂ → ℂ} {U : Set ℂ}
variable {s : ℂ} {d C R B D K x y : ℝ} {n : ℕ}

/-- The closed real segment regarded as a subset of the complex plane. -/
def slice (R : ℝ) : Set ℂ := Complex.ofReal '' uIcc (-R) R

lemma slice_compact (R : ℝ) : IsCompact (slice R) :=
  isCompact_uIcc.image Complex.continuous_ofReal

lemma slice_mem {t : ℝ} (ht : t ∈ uIcc (-R) R) : (t:ℂ) ∈ slice R :=
  mem_image_of_mem _ ht

lemma slice_bound (hR : 0 < R) {z : ℂ} (hz : z ∈ slice R) : ‖z‖ ≤ R := by
  obtain ⟨t,ht,rfl⟩ := hz
  exact mem_closedBall_zero_iff.mp (lift_interval hR le_rfl ht)

/-- The analytic component of the origin contains the full real axis. -/
lemma region_of_real (h : ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (0,t)) :
    ∃ U : Set ℂ, Region F U ∧ IsPreconnected U ∧ ∀ R : ℝ, slice R ⊆ U := by
  let W := {z : ℂ | AnalyticAt ℂ (Function.uncurry F) (0,z)}
  have ho : IsOpen W :=
    (isOpen_analyticAt ℂ _).preimage (by fun_prop : Continuous (fun z : ℂ => ((0:ℂ),z)))
  have hw : range Complex.ofReal ⊆ W := by rintro _ ⟨t,rfl⟩; exact h t
  have hz : (0:ℂ) ∈ range Complex.ofReal := ⟨0,Complex.ofReal_zero⟩
  have hc := (isPreconnected_range Complex.continuous_ofReal).subset_connectedComponentIn hz hw
  exact ⟨connectedComponentIn W 0,⟨ho.connectedComponentIn,hc hz,
    fun _ hu => connectedComponentIn_subset W 0 hu⟩,isPreconnected_connectedComponentIn,
    fun _ => (image_subset_range _ _).trans hc⟩

def truncated (F : ℂ → ℂ → ℂ) (R : ℝ) (s : ℂ) :=
  ∫ t : ℝ in -R..R, gauss s t * F s t

/-- Normalize by the common Gaussian weight at the two endpoints. -/
def normalized (F : ℂ → ℂ → ℂ) (R : ℝ) (s : ℂ) :=
  truncated F R s / gauss s R

def boundaryTerm (F : ℂ → ℂ → ℂ) (R : ℝ) (n : ℕ) :=
  prim F n R - prim F n (↑(-R) : ℂ)

lemma weight_ne (s z : ℂ) : gauss s z ≠ 0 := Complex.exp_ne_zero _

lemma weight_symm (s : ℂ) (R : ℝ) : gauss s (↑(-R) : ℂ) = gauss s R := by
  simp [gauss]

lemma normalized_zero (h : Disk F (slice R) d C) (hd : 0 < d) (hs : ‖s‖ ≤ d/2) :
    normalized (residual F 0) R s = normalized F R s := by
  unfold normalized truncated
  exact congrArg (· / gauss s R) (intervalIntegral.integral_congr
    (fun t ht => congrArg (gauss s t * ·) (h.residual_zero hd hs (slice_mem ht))))


lemma normalized_step (h : Disk F (slice R) d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hU : slice R ⊆ U) (hr : Primitive.Regular F n)
    (hs : ‖s‖ ≤ d/2) (hn : s ≠ 0) :
    normalized (residual F n) R s =
      s * (normalized (residual F (n+1)) R s + boundaryTerm F R (n+1)) := by
  let f := fun j (t : ℝ) => gauss s t * residual F j s t
  have hi (j : ℕ) : IntervalIntegrable (f j) volume (-R) R := by
    have hg := ((gauss_cont s).comp Complex.continuous_ofReal).continuousOn
      (s:=uIcc (-R) R)
    have hj := (h.residual_cont_z hd hC H hU hs j).comp
      Complex.continuous_ofReal.continuousOn (fun _ ht => slice_mem ht)
    exact (hg.mul hj).intervalIntegrable
  have hder : ∀ t ∈ uIcc (-R) R,
      HasDerivAt (fun t : ℝ => gauss s t * prim F (n+1) t)
        (f n t / s - f (n+1) t) t :=
    fun _ ht => (h.deriv_step hd hC H hU hs hn hr (slice_mem ht)).comp_ofReal
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (((hi n).div_const s).sub (hi (n+1)))
  rw [intervalIntegral.integral_sub ((hi n).div_const _) (hi (n+1)),weight_symm] at he
  erw [intervalIntegral.integral_div] at he
  have hw := weight_ne s R
  unfold normalized truncated boundaryTerm
  unfold f at he
  field_simp
  field_simp at he
  change truncated (residual F n) R s - s * truncated (residual F (n+1)) R s =
    s * gauss s R * boundaryTerm F R (n+1) at he
  unfold truncated boundaryTerm at he
  linear_combination he

end Truncation

end Low

end MMSE
