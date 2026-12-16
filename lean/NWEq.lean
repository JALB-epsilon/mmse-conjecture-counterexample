import NWSymmetric
import NWTail

/-! # Flat agreement determines the entire positive MMSE curve -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace Representation

open Metric Low
variable {μ ν : Measure ℝ} {a s d C r : ℝ} {F : ℂ → ℂ → ℂ} {l : Filter ℝ}

lemma contrast_flat (R : Representation μ) (S : Representation ν)
    (hl : l ≤ 𝓝[>] 0)
    (h : ∀ n : ℕ, Tendsto (fun s => (mmse μ s - mmse ν s)/s^n) l (𝓝 0)) :
    Flat l (R.contrast S) := by
  obtain ⟨d,C,hd,hc,hD⟩ := R.contrast_control S
  refine GaussianTail.transfer hl hc ?_ (fun _ hs => (R.contrast_formula S hs).1) ?_
  · filter_upwards [Primitive.small hd] with s hs
    exact fun t => (hD s ((Complex.norm_of_nonneg hs.1.le).trans_le hs.2) t).2
  intro n
  have hu : Continuous (fun s : ℝ => 2*√(2*π*s)) := by fun_prop
  have ht := (hu.tendsto 0).mono_left (hl.trans nhdsWithin_le_nhds)
  have hv := (Complex.continuous_ofReal.tendsto _).comp (ht.mul (h n))
  rw [mul_zero,Complex.ofReal_zero] at hv
  refine hv.congr' ?_
  filter_upwards [hl self_mem_nhdsWithin] with s hs
  rw [(R.contrast_formula S hs).2, Function.comp_apply, ← mul_div_assoc, Complex.ofReal_div,
    Complex.ofReal_pow]

variable [l.NeBot]

theorem flat_eq (R : Representation μ) (S : Representation ν)
    (hl : l ≤ 𝓝[>] 0)
    (h : ∀ n : ℕ, Tendsto (fun s => (mmse μ s - mmse ν s)/s^n) l (𝓝 0)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, mmse μ s = mmse ν s := by
  obtain ⟨d,C,hd,hc,hD⟩ := R.contrast_control S
  have hu := flat_identity hl (R.contrast_flat S hl h) (R.contrast_even S) hd hc hD
  filter_upwards [hu,self_mem_nhdsWithin] with s hz hs
  have hp : 0 < s := hs
  rw [(R.contrast_formula S hp).2, Complex.ofReal_eq_zero] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))

theorem flat_global (R : Representation μ) (S : Representation ν)
    (hl : l ≤ 𝓝[>] 0)
    (h : ∀ n : ℕ, Tendsto (fun s => (mmse μ s - mmse ν s)/s^n) l (𝓝 0)) :
    ∀ s : ℝ, 0 < s → mmse μ s = mmse ν s := by
  obtain ⟨r,hr,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (R.flat_eq S hl h)
  obtain ⟨a,ha,hb⟩ := exists_between (show 0 < r from hr)
  have hm : mmse μ =ᶠ[𝓝 a] mmse ν := by
    filter_upwards [Ioo_mem_nhds ha hb] with s hs
    exact he hs
  have hR : AnalyticOnNhd ℝ (mmse μ) (Ioi 0) := fun _ hs => R.analytic hs
  have hS : AnalyticOnNhd ℝ (mmse ν) (Ioi 0) := fun _ hs => S.analytic hs
  exact fun _ hs => hR.eqOn_of_preconnected_of_eventuallyEq hS isPreconnected_Ioi
    (show a ∈ Ioi (0:ℝ) from ha) hm hs

end Representation

end SamplingLaw

end MMSE
