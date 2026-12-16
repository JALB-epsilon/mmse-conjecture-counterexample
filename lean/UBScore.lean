import UBModel

/-! # Reduction of the packet score to the Mellin tail -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d}
variable (p)

def movingCost (C K : ℝ) :=
  3*segmentCost k d C K + 512*ordinaryCost C K + 120*p.gapCost C K

lemma model_upper (N : ℝ) (ζ : ℂ) :
    upper (Mellin.weighted ζ (p.modelGain N)) (start N) height =
      p.modelFactor N * Mellin.tail N ζ (logistic N) := by
  rw [p.model_eq,upper_const_mul,upper_tail]

lemma model_junction (hN : 10000 ≤ N) (ζ : ℂ) :
    Junction N (Mellin.weighted ζ (p.modelGain N)) := by
  rw [p.model_eq]
  exact (Junction.logistic_model hN ζ).const_mul _

variable {p}
namespace RegularAt

lemma movingCost_nonneg (h : p.RegularAt C N) (K : ℝ) : 0 ≤ p.movingCost C K := by
  have ha := h.segment_nonneg K
  have hb := ordinaryCost_nonneg C K
  have hc := p.gapCost_nonneg h.C_pos.le K
  unfold movingCost
  positivity

lemma partition (h : p.RegularAt C N) (ζ : ℂ) :
    Mellin.weighted ζ (p.complexDiff N) =
      Mellin.weighted ζ (p.ordinaryGain N) + p.residual N ζ +
        Mellin.weighted ζ (p.modelGain N) := by
  rw [p.residual_eq]
  ext1 s
  simp only [Pi.add_apply,Pi.sub_apply,Mellin.weighted,h.split]
  ring

/-- The estimates hold uniformly over the entire moving rectangle. -/
theorem moving_error (h : p.RegularAt C N) (hk : 2*(K+2) < (k:ℝ)) (hζ : Tilt C K N ζ) :
    ‖p.score N ζ - p.modelFactor N * Mellin.tail N ζ (logistic N)‖ ≤
      p.movingCost C K * N^5 * Real.exp (-9*N/4) := by
  obtain ⟨hs,hs'⟩ := h.segment hk hζ
  obtain ⟨ho,ho'⟩ := h.ordinary_high hζ
  obtain ⟨hr,hr'⟩ := h.residual_high hζ
  have hj : Junction N (Mellin.weighted ζ (p.ordinaryGain N)) :=
    ⟨hζ.vertical fun _ ht _ => h.ordinary_analytic ht, ho⟩
  have hm := p.model_junction hζ.level ζ
  have hf : Junction N (Mellin.weighted ζ (p.complexDiff N)) := by
    rw [h.partition]
    exact (hj.add hr).add hm
  have he : upper (Mellin.weighted ζ (p.complexDiff N)) (start N) height =
      upper (Mellin.weighted ζ (p.ordinaryGain N)) (start N) height +
        upper (p.residual N ζ) (start N) height + p.modelFactor N * Mellin.tail N ζ (logistic N) := by
    rw [h.partition,(hj.add hr).upper_add hm,hj.upper_add hr,p.model_upper]
  rw [p.score_mellin, hf.splice hζ.start_pos.le hs, he, ← add_assoc, add_sub_cancel_right]
  refine (norm_add_le _ _).trans ((add_le_add hs'
    ((norm_add_le _ _).trans (add_le_add ho' hr'))).trans_eq ?_)
  unfold movingCost
  ring

end RegularAt

end Pattern

end Inverse

end MMSE
