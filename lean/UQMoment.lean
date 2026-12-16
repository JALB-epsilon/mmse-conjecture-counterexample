import UJSetup
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.StdSimplex

/-! # Positive quadrature for finitely many continuous functions -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Quadrature

open scoped Interval

abbrev Vec (k : ℕ) := Fin k → ℝ

variable {k : ℕ} {b : ℝ} {f : ℝ → Vec k}

def sums (f : ℝ → Vec k) (b : ℝ) (n : ℕ) : Set (Vec k) :=
  (fun z : Vec n × Vec n => ∑ i, z.2 i • f (z.1 i)) ''
    (Icc 0 (fun _ => b) ×ˢ stdSimplex ℝ (Fin n))

lemma sums_closed (hf : Continuous f) (b : ℝ) (n : ℕ) : IsClosed (sums f b n) := by
  have hc : IsCompact (Icc (0:Vec n) (fun _ => b) ×ˢ stdSimplex ℝ (Fin n)) :=
    isCompact_Icc.prod (isCompact_stdSimplex _ _)
  exact (hc.image (show Continuous (fun z : Vec n × Vec n => ∑ i, z.2 i • f (z.1 i))
    by fun_prop)).isClosed

lemma hull_subset (b : ℝ) (f : ℝ → Vec k) :
    convexHull ℝ (f '' Icc 0 b) ⊆ ⋃ n ∈ Finset.range (k+2), sums f b n := by
  intro x hx
  obtain ⟨ι,hi,z,w,hz,hind,hw,h1,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let e := (Fintype.equivFin ι).symm
  have hn : Fintype.card ι < k+2 := by
    have hh := hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [Vec,Module.finrank_pi,Nat.lt_succ_iff] using hh
  have hh (i : Fin (Fintype.card ι)) : ∃ y ∈ Icc 0 b, f y = z (e i) :=
    hz (mem_range_self (e i))
  choose t ht hft using hh
  refine mem_biUnion (Finset.mem_range.mpr hn) ?_
  refine ⟨(t,w ∘ e),⟨⟨fun i => (ht i).1,fun i => (ht i).2⟩,fun i => (hw (e i)).le,?_⟩,?_⟩
  · exact (e.sum_comp w).trans h1
  simp only [Function.comp_apply,hft]
  exact (e.sum_comp (fun i => w i • z i)).trans he

lemma quadrature (hb : 0 < b) (hf : Continuous f) :
    ∃ n : ℕ, ∃ t w : Vec n, n ≤ k+1 ∧
      (∀ i, t i ∈ Icc 0 b) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = b ∧
      ∫ y in Ioc 0 b, f y = ∑ i, w i • f (t i) := by
  have hc := closure_minimal (hull_subset b f) (isClosed_biUnion_finset
    (fun i _ => sums_closed hf b i))
  have h₀ : volume (Ioc 0 b) ≠ 0 := by rw [Real.volume_Ioc,sub_zero]; positivity
  have h : ∀ᵐ y ∂volume.restrict (Ioc 0 b), f y ∈ convexHull ℝ (f '' Icc 0 b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact subset_convexHull ℝ _ ⟨y,Ioc_subset_Icc_self hy,rfl⟩
  have hx := hc ((convex_convexHull ℝ _).set_average_mem_closure h₀
    (by rw [Real.volume_Ioc]; finiteness) h hf.integrableOn_Ioc)
  rw [setAverage_eq,Real.volume_real_Ioc,sub_zero,max_eq_left hb.le] at hx
  obtain ⟨n,hn,⟨t,w⟩,⟨⟨ht,ht'⟩,hw,hs⟩,he⟩ := mem_iUnion₂.mp hx
  refine ⟨n,t,fun i => b*w i,Nat.le_of_lt_succ (Finset.mem_range.mp hn),
    fun i => ⟨ht i,ht' i⟩,fun i => mul_nonneg hb.le (hw i),?_,?_⟩
  · rw [← Finset.mul_sum,hs,mul_one]
  have hh := congrArg (b • ·) he
  simp only [Finset.smul_sum,smul_smul,mul_inv_cancel₀ hb.ne',one_smul] at hh
  exact hh.symm


lemma moments (hb : 0 < b) (k : ℕ) :
    ∃ n : ℕ, ∃ t w : Vec n, n ≤ k+1 ∧
      (∀ i, t i ∈ Icc 0 b) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = b ∧
      ∀ j < k, (∫ y : ℝ in 0..b, y^j) = ∑ i, w i * t i ^ j := by
  let f : ℝ → Vec k := fun y j => y^j.val
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨n,t,w,hn,ht,hw,hs,he⟩ := quadrature hb hf
  refine ⟨n,t,w,hn,ht,hw,hs,fun j hj => ?_⟩
  let e : Vec k →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨j,hj⟩
  rw [intervalIntegral.integral_of_le hb.le]
  change (∫ y in Ioc 0 b, e (f y)) = _
  rw [e.integral_comp_comm hf.integrableOn_Ioc,he,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

end Quadrature

end Inverse

end MMSE
