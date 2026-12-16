import MPartition

/-! # Conditional risks with the run revealed -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d δ a b h t u : ℝ} {n m i j k : ℕ}

namespace Runs
variable (J : Runs μ d δ)
include J

lemma sums {f : ℝ → ℝ} (hf : Integrable f μ) :
    HasSum (fun z : Start μ d => ∑ x ∈ J.sites z, mass μ x*f x) (∫ x, f x ∂μ) := by
  haveI := J.countable
  have hs := hasSum_integral_iUnion (f:=f) (μ:=μ)
    (fun z => (J.sites z).measurableSet) J.pairwise hf.integrableOn
  rw [J.cover,setIntegral_eq_integral_of_ae_compl_eq_zero
    (by filter_upwards [Measure.support_mem_ae (μ:=μ)] with x hx using fun h => (h hx).elim)] at hs
  exact hs.congr_fun (fun z => by rw [integral_finset _ _ hf.integrableOn];rfl)

lemma normalized : HasSum (fun z : Start μ d => mass μ z.val * J.size z) 1 := by
  have hs := J.sums (integrable_const (μ:=μ) (1:ℝ))
  simp only [mul_one, integral_const,probReal_univ,one_smul] at hs
  apply hs.congr_fun
  intro z
  rw [Finset.sum_congr rfl (g:=fun _ => mass μ z.val) (fun x hx => J.uniform z hx),
    Finset.sum_const, nsmul_eq_mul,sites,grid_card _ J.pos,mul_comm]

lemma weights_pos (z : Start μ d) : ∀ x ∈ J.sites z, 0 < mass μ x :=
  fun _ hx => J.sep.positive J.pos (J.subset z hx)

def revealed (s y : ℝ) := ∑' z : Start μ d, blockRisk (J.sites z) (mass μ) s y

lemma revealed_nn (s y : ℝ) : 0 ≤ J.revealed s y :=
  tsum_nonneg (fun z => block_nn (J.weights_pos z) s y)

lemma allocation (hi : Integrable (fun x : ℝ => x^2) μ) (s y : ℝ) :
    Summable (fun z => blockRisk (J.sites z) (mass μ) s y) ∧
    J.revealed s y ≤ risk μ s y ∧
    (risk μ s y ≤ J.revealed s y →
      ∀ z, center (J.sites z) (scores (mass μ) s y) = average μ s y) := by
  let v := average μ s y
  let w := scores (mass μ) s y
  have hs : HasSum (fun z => atPoint (J.sites z) w v) (risk μ s y) := by
    simpa only [atPoint,w,scores,mul_assoc] using J.sums (cost_int hi s y v)
  have hl (z) : blockRisk (J.sites z) (mass μ) s y ≤ atPoint (J.sites z) w v :=
    energy_min (scores_pos (J.weights_pos z) _ _) _
  have ht := hs.summable.of_nonneg_of_le
    (fun z => block_nn (J.weights_pos z) s y) hl
  refine ⟨ht,(ht.tsum_le_tsum hl hs.summable).trans_eq hs.tsum_eq,fun he z => ?_⟩
  apply energy_tight (scores_pos (J.weights_pos z) _ _) (J.nonempty z)
  by_contra! h
  exact (ht.tsum_lt_tsum hl (i:=z) h hs.summable).not_ge (hs.tsum_eq.trans_le he)

lemma centers_order {z u : Start μ d} (h : z.val < u.val) (s y : ℝ) :
    center (J.sites z) (scores (mass μ) s y) < center (J.sites u) (scores (mass μ) s y) := by
  refine lt_of_lt_of_le ?_ (center_ge (scores_pos (J.weights_pos u) _ _) (J.nonempty _)
    (l:=u.val) (fun _ hx => (grid_bounds J.pos hx).1))
  exact center_lt (scores_pos (J.weights_pos z) _ _) (J.nonempty _)
    (fun _ hx => (grid_bounds J.pos hx).2.trans_le (J.separated h))

lemma revealed_equal (hi : Integrable (fun x : ℝ => x^2) μ)
    (he : risk μ s y ≤ J.revealed s y) (z u : Start μ d) : z = u := by
  have hf := (J.allocation hi s y).2.2 he
  apply Subtype.ext
  rcases lt_trichotomy z.val u.val with h|h|h
  · exact False.elim ((J.centers_order h s y).ne ((hf z).trans (hf u).symm))
  · exact h
  exact False.elim ((J.centers_order h s y).ne ((hf u).trans (hf z).symm))
end Runs


end MMSE
