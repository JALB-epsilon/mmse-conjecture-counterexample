import ZEqual
import ZCDetect
import ZGReduction

/-! # Finite inputs are determined by agreement to every order at zero -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {S : Set ℂ} {a b c d t L : ℝ} {i k n : ℕ}
  {f g h : ℝ → ℂ → ℂ} {u v w : ℂ → ℂ} {z : ℂ}
  {X Y U V : Track} {P Q J K : TraceRow} {A B : Model}


variable {l : Filter ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma Flat.swap (h : Flat l (error A B)) : Flat l (error B A) := by
  filter_upwards [h] with r hr n
  have ht := (hr n).neg
  rw [neg_zero] at ht
  refine ht.congr fun s => ?_
  have h0 (s z : ℂ) : error B A s z = -error A B s z := (neg_sub _ _).symm
  simp only [h0,mul_neg,intervalIntegral.integral_neg,neg_div]

theorem exact_model [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hf : Flat l (error A B)) : A.same B := by
  obtain ⟨S,hs,ha,hb,hh⟩ := detect_circle hl hf
  obtain ⟨T,ht,hb',ha',hh'⟩ := detect_circle hl hf.swap
  have hr := le_antisymm (Model.compare_radii hs ha hb hh) (Model.compare_radii ht hb' ha' hh')
  rcases Model.compare_ends hs ha hb hh hr with he|he
  · exact Model.oriented hs ha he hh
  apply Model.same.reflect
  apply Model.oriented hs ha he
  have heq : error A B.mirror = error A B := by
    funext s z
    rw [error,error,Model.mirror_sym]
  rwa [heq]

theorem finite_flat (hμ : μ.support.Finite) (hν : ν.support.Finite)
    [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (hf : ∀ n : ℕ, Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^n) l (𝓝 0)) :
    congruent μ ν :=
  finite_reduction hμ hν hl hf (fun _ _ h => exact_model hl h)

theorem near_zero (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (hf : ∃ᶠ s : ℝ in 𝓝[>] 0, mmse μ s = mmse ν s) :
    congruent μ ν := by
  let S := {s | mmse μ s = mmse ν s}
  let l := (𝓝[>] (0:ℝ)) ⊓ 𝓟 S
  haveI : l.NeBot := frequently_iff_neBot.mp hf
  refine finite_flat (l:=l) hμ hν inf_le_left fun n => ?_
  refine tendsto_const_nhds.congr' ?_
  have he : ∀ᶠ s in l, mmse μ s = mmse ν s :=
    (eventually_principal.mpr (show ∀ s ∈ S, mmse μ s = mmse ν s from fun _ hs => hs)).filter_mono inf_le_right
  filter_upwards [he] with s hs
  rw [hs,sub_self,zero_div]

end Low

end MMSE
