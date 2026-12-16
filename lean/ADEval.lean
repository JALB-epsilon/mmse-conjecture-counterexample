import ADChart
import ADDivide

/-! # Smooth responses when the three sites are simultaneously contracted -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

open scoped ContDiff
open Sampling

private lemma dilate_eval (w x : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    eval w (fun i => r*x i) s = r^2 * eval w x (r^2*s) := by
  have hk (i : Fin 3) (y : ℝ) : K s (r*x i) y = K (r^2*s) (x i) y := by
    rw [K_eq,K_eq,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]
    ring_nf
  rw [eval,eval,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hk]
  have h1 (i : Fin 3) :
      w i * K (r^2*s) (x i) y * (r*x i) = r*(w i * K (r^2*s) (x i) y * x i) := by ring
  have h2 (i : Fin 3) :
      w i * K (r^2*s) (x i) y * (r*x i)^2 = r^2*(w i*K (r^2*s) (x i) y*(x i)^2) := by ring
  simp only [h1,h2,← Finset.mul_sum]
  ring

namespace Chart

variable {p : Params → Triple ℝ} {z₀ z : Params} (A : Chart p z₀)

def massAt (z : Params) (i : Fin 3) := (p z).w (A.sites i z)
def position (z : Params) (i : Fin 3) := A.sites i z

def priorAt (r : ℝ) (z : Params) := prior (A.massAt z) (fun i => r*A.sites i z)
def response (r : ℝ) (z : Params) := eval (A.massAt z) (fun i => r*A.sites i z)

lemma mass_pos (hz : z ∈ A.U) (i : Fin 3) : 0 < A.massAt z i := by
  obtain ⟨X,_⟩ := A.model z hz
  exact X.positive_weight _

lemma induces (X : Spectrum (p z)) (h : ∀ i, X.site i = A.sites i z) :
    prior (A.massAt z) (A.position z) = X.law := by
  rw [prior,Spectrum.law,atomic,Spectrum.S,Finset.sum_image X.distinct.injOn]
  simp only [massAt,position,h]

lemma as_law (hz : z ∈ A.U) (r : ℝ) :
    A.response r z = mmse (A.priorAt r z) :=
  eval_eq (A.mass_pos hz) _

lemma scaled (X : Spectrum (p z)) (h : ∀ i, X.site i = A.sites i z)
    {r : ℝ} (hr : 0 < r) (s : ℝ) :
    A.response r z s = r^2 * mmse X.law (r^2*s) := by
  have hp (i : Fin 3) : 0 < A.massAt z i := X.positive_weight _
  change eval (A.massAt z) (fun i => r * A.position z i) s = _
  rw [dilate_eval _ _ hr,eval_eq hp,A.induces X h]

lemma dilate (z : Params) {a : ℝ} (ha : 0 < a) (r s : ℝ) :
    A.response (a*r) z s = a^2 * A.response r z (a^2*s) := by
  simp only [response,mul_assoc]
  exact dilate_eval _ (fun i => r * A.sites i z) ha _

lemma probability (hz : z ∈ A.U) (r : ℝ) : IsProbabilityMeasure (A.priorAt r z) := by
  obtain ⟨X,hX⟩ := A.model z hz
  refine prior_prob (A.mass_pos hz) ?_ _
  simpa only [Spectrum.S,Finset.sum_image X.distinct.injOn,hX] using X.total

lemma exact_card (hz : z ∈ A.U) {r : ℝ} (hr : 0 < r) :
    (A.priorAt r z).support.Finite ∧ (A.priorAt r z).support.ncard = 3 := by
  obtain ⟨X,hX⟩ := A.model z hz
  let f (i : Fin 3) := r * A.sites i z
  have hi : Function.Injective f := by
    intro i j h
    apply X.distinct
    rw [hX,hX]
    exact mul_left_cancel₀ hr.ne' h
  let T := Finset.univ.image f
  let w (x : ℝ) := (p z).w (x/r)
  have he : A.priorAt r z = atomic T w := by
    rw [priorAt,prior,atomic,Finset.sum_image hi.injOn]
    simp only [f,w,massAt,mul_div_cancel_left₀ _ hr.ne']
  rw [he,atomic_support (fun _ _ => X.positive_weight _)]
  exact ⟨T.finite_toSet,by rw [Set.ncard_coe_finset,Finset.card_image_of_injective _ hi]; simp⟩

lemma response_smooth {U : Set (ℝ × Params)} (ho : IsOpen U) (hU : U ⊆ cylinder A.U)
    {r : ℝ × Params → ℝ} (hr : ContDiff ℝ ∞ r) {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (fun v => A.response (r v) v.2 s) U := by
  have h (z : ℝ × Params) (hz : z ∈ U) : z.2 ∈ A.U := (hU hz).2
  exact eval_joint ho (fun i z => A.massAt z.2 i) (fun i z => r z * A.sites i z.2)
    (fun _ => s) (fun i => (A.weights i).comp contDiffOn_snd h)
    (fun i => hr.contDiffOn.mul ((A.smooth i).comp contDiffOn_snd h))
    contDiffOn_const (fun z hz => A.mass_pos (h z hz)) (fun _ _ => hs)

end Chart


end Design

end Three

end MMSE
