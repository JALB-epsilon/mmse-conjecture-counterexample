import MMinimum
import MTransport

/-! # Translation of channels and centered probability laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {μ ν : Measure ℝ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def recenter (μ : Measure ℝ) (a : ℝ) : Measure ℝ := μ.map (fun x => x-a)

instance recenter_prob (a : ℝ) : IsProbabilityMeasure (recenter μ a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma recenter_square (hi : Integrable (fun x : ℝ => x^2) μ) (a : ℝ) :
    Integrable (fun x : ℝ => x^2) (recenter μ a) := by
  rw [recenter,integrable_map_measure (by fun_prop) (by fun_prop)]
  have hh := (second hi).sub (memLp_const a)
  exact (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh

lemma recenter_mean (hi : Integrable (fun x : ℝ => x^2) μ) :
    (∫ x, x ∂recenter μ (∫ x, x ∂μ)) = 0 := by
  have hx := (second hi).integrable (by norm_num)
  rw [recenter,integral_map (by fun_prop) (by fun_prop),integral_sub hx (integrable_const _)]
  simp

lemma recenter_cost (μ : Measure ℝ) (a s y v : ℝ) :
    MMSE.cost (recenter μ a) s (y-√s*a) (v-a) = MMSE.cost μ s y v := by
  have hk : Measurable (fun x : ℝ => K s x (y-√s*a)*(x-(v-a))^2) := by
    simp only [K_eq]
    fun_prop
  rw [MMSE.cost,MMSE.cost,recenter,integral_map (by fun_prop)
    hk.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [K_eq,K_eq,show y-√s*a-√s*(x-a) = y-√s*x by ring,sub_sub_sub_cancel_right]

lemma recenter_mmse (hi : Integrable (fun x : ℝ => x^2) μ) (a s : ℝ) :
    mmse (recenter μ a) s = mmse μ s := by
  rw [mmse,mmse,←integral_sub_right_eq_self _ (√s*a)]
  apply integral_congr_ae
  filter_upwards with y
  apply le_antisymm
  · exact (minimum (recenter_square hi a) _ _ (average μ s y-a)).trans_eq
      (recenter_cost μ a s y _)
  · let v := average (recenter μ a) s (y-√s*a)
    have h := minimum hi s y (v+a)
    rw [←recenter_cost μ a,add_sub_cancel_right] at h
    exact h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma recenter_pull {a b : ℝ} (hc : congruent (recenter μ a) (recenter ν b)) :
    congruent μ ν := by
  obtain ⟨c,r,hr,h⟩ := hc
  refine ⟨c+b-r*a,r,hr,?_⟩
  unfold recenter at h
  have h' := congrArg (Measure.map (fun y : ℝ => y+b)) h
  rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h'
  rw [show (fun y : ℝ => y+b) ∘ (fun x => x-b) = id by funext x; simp,Measure.map_id] at h'
  rw [h']
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

omit [IsProbabilityMeasure μ] in
lemma recenter_carrier {A : Set ℝ} (hA : A.Countable) (ha : μ Aᶜ = 0) (a : ℝ) :
    ∃ B : Set ℝ, B.Countable ∧ recenter μ a Bᶜ = 0 := by
  let f := fun x : ℝ => x-a
  refine ⟨f '' A,hA.image f,?_⟩
  rw [recenter,Measure.map_apply (by fun_prop) (hA.image f).measurableSet.compl]
  exact measure_mono_null (fun x h hx => h (mem_image_of_mem f hx)) ha

end Inverse

end MMSE
