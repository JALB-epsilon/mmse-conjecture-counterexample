import MEndpoint

/-! # Integrated risks of finite subconfigurations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

def scores (w : ℝ → ℝ) (s y x : ℝ) := w x*K s x y
def blockRisk (S : Finset ℝ) (w : ℝ → ℝ) (s y : ℝ) := energy S (scores w s y)
def blockMM (S : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) := ∫ y, blockRisk S w s y

lemma scores_pos (hw : ∀ x ∈ S, 0 < w x) (s y : ℝ) (x : ℝ) (hx : x ∈ S) :
    0 < scores w s y x := mul_pos (hw x hx) (K_pos _ _ _)

lemma block_nn (hw : ∀ x ∈ S, 0 < w x) (s y : ℝ) : 0 ≤ blockRisk S w s y :=
  energy_nn (scores_pos hw _ _)

lemma block_meas (S : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) : Measurable (blockRisk S w s) := by
  unfold blockRisk energy atPoint center scores K gaussianPDFReal
  fun_prop

lemma block_int (hw : ∀ x ∈ S, 0 < w x) (s : ℝ) : Integrable (blockRisk S w s) := by
  have hi : Integrable (fun y => atPoint S (scores w s y) 0) :=
    integrable_finset_sum S (f:=fun x y => scores w s y x*(x-0)^2)
      fun x _ => ((K_int s x).const_mul (w x)).mul_const _
  apply hi.mono' (block_meas _ _ _).aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (block_nn hw s y)]
  exact energy_min (scores_pos hw _ _) _

lemma block_scale (hw : ∀ x ∈ S, 0 < w x) (hc : 0 < c)
    (he : ∀ x ∈ S, v x = c*w x) (s : ℝ) :
    blockMM S v s = c*blockMM S w s := by
  rw [blockMM,blockMM,←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => energy_scale (scores_pos hw _ _) hc ?_)
  intro x hx
  rw [scores,scores,he x hx,mul_assoc]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
lemma risk_block (hi : Integrable (fun x : ℝ => x^2) μ) (hs : μ.support = ↑S)
    (hp : ∀ x ∈ S, 0 < mass μ x) (s y : ℝ) : risk μ s y = blockRisk S (mass μ) s y := by
  have he (t : ℝ) : cost μ s y t = atPoint S (scores (mass μ) s y) t := by
    have ha : ∀ᵐ x ∂μ, x ∉ (S:Set ℝ) → K s x y*(x-t)^2 = 0 := by
      filter_upwards [Measure.support_mem_ae (μ:=μ)] with x hx
      rw [hs] at hx
      exact fun h => (h hx).elim
    rw [cost,←setIntegral_eq_integral_of_ae_compl_eq_zero ha,
      integral_finset S _ (cost_int hi _ _ _).integrableOn]
    simp [scores,atPoint,mass,mul_assoc]
  exact le_antisymm ((minimum hi s y (center S (scores (mass μ) s y))).trans_eq (he _))
    ((energy_min (scores_pos hp s y) _).trans_eq (he (average μ s y)).symm)

lemma mmse_block (hi : Integrable (fun x : ℝ => x^2) μ) (hs : μ.support = ↑S)
    (hp : ∀ x ∈ S, 0 < mass μ x) (s : ℝ) : mmse μ s = blockMM S (mass μ) s := by
  simp only [mmse,blockMM,risk_block hi hs hp]


end MMSE
