import MRate

/-! # Weighted sums on a separated support -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def mass (μ : Measure ℝ) (x : ℝ) := μ.real {x}
def W (μ : Measure ℝ) (s y x : ℝ) := mass μ x*K s x y

lemma mass_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ mass μ x := measureReal_nonneg
lemma W_nonneg (μ : Measure ℝ) (s y x : ℝ) : 0 ≤ W μ s y x :=
  mul_nonneg (mass_nonneg μ x) (K_pos s x y).le

omit [IsProbabilityMeasure μ] in
lemma mass_off (hx : x ∉ μ.support) : mass μ x = 0 := by
  have hm : μ {x} = 0 := by
    apply measure_mono_null (t:=μ.supportᶜ) (singleton_subset_iff.mpr hx)
    exact Measure.support_mem_ae (μ:=μ)
  simp [mass,measureReal_def,hm]

namespace Spaced
variable (H : Spaced μ d) (hd : 0 < d)
include H hd
lemma positive (hx : x ∈ μ.support) : 0 < mass μ x :=
  ENNReal.toReal_pos (H.atom hd hx).ne' (measure_ne_top _ _)

lemma W_pos (hx : x ∈ μ.support) (s y : ℝ) : 0 < W μ s y x :=
  mul_pos (H.positive hd hx) (K_pos _ _ _)

omit [IsProbabilityMeasure μ] in
lemma integrate (hf : Integrable f μ) :
    HasSum (fun x => mass μ x * f x) (∫ x, f x ∂μ) := by
  haveI := (H.countable hd).to_subtype
  let g := fun x : μ.support => ({x.val} : Set ℝ)
  have hu : (⋃ i, g i) = μ.support := by
    ext x
    simp [g]
  have ht : Pairwise (Function.onFun Disjoint g) := by
    intro a b hab
    exact disjoint_singleton.mpr (fun h => hab (Subtype.ext h))
  have hs := hasSum_integral_iUnion (f:=f) (μ:=μ) (fun i => measurableSet_singleton _) ht
    hf.integrableOn
  rw [hu,setIntegral_eq_integral_of_ae_compl_eq_zero
    (by filter_upwards [Measure.support_mem_ae (μ:=μ)] with i hi using fun h => (h hi).elim)] at hs
  refine (hasSum_subtype_iff_of_support_subset (s:=μ.support) ?_).mp ?_
  · intro x hx
    by_contra h
    exact hx (by simp [mass_off h])
  simpa only [g,integral_singleton,smul_eq_mul,Function.comp_def,mass] using hs

lemma masses : HasSum (mass μ) 1 := by
  simpa using H.integrate hd (integrable_const (μ:=μ) (1:ℝ))

lemma normalizer (s y : ℝ) : HasSum (W μ s y) (∫ x, K s x y ∂μ) :=
  H.integrate hd (kernel_sum μ s y).1

lemma centered (hi : Integrable (fun x : ℝ => x^2) μ) (s y : ℝ) :
    HasSum (fun x => W μ s y x*(x-average μ s y)) 0 := by
  have hh : Integrable (fun x => K s x y*(x-average μ s y)) μ :=
    kernel_product (((second hi).integrable (by norm_num)).sub (integrable_const _)) s y
  simpa only [W,mul_assoc,(posterior hi s y _).mpr rfl] using H.integrate hd hh

lemma costs (hi : Integrable (fun x : ℝ => x^2) μ) (s y v : ℝ) :
    HasSum (fun x => W μ s y x*(x-v)^2) (cost μ s y v) := by
  simpa only [W,mul_assoc,cost] using H.integrate hd (cost_int hi s y v)
end Spaced


end MMSE
