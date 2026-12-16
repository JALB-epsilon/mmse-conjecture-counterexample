import SPAlgebra
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Differentiating Gaussian expectations with respect to finite-dimensional parameters -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Module
open scoped Real ContDiff Topology
namespace MMSE.Sampling.GaussianExpr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma clm_decomposition {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (A : E →L[ℝ] ℝ) :
    A = ∑ i, A (b i) • (b.coord i).toContinuousLinearMap := by
  ext x
  rw [ContinuousLinearMap.sum_apply]
  calc
    A x = A (∑ i, b.repr x i • b i) := congrArg A (b.sum_repr x).symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,ContinuousLinearMap.smul_apply]
      change b.repr x i * A (b i) = A (b i) * b.repr x i
      exact mul_comm _ _

private lemma clm_continuous {d : ℝ → E →L[ℝ] ℝ}
    (hd : ∀ v, Continuous (fun y => d y v)) : Continuous d := by
  let b := finBasis ℝ E
  have he : d = fun y => ∑ i, d y (b i) • (b.coord i).toContinuousLinearMap :=
    funext fun y => clm_decomposition b (d y)
  rw [he]
  exact continuous_finset_sum _ fun i _ => (hd (b i)).smul continuous_const

/-- Finitely many scalar bounds suffice for a bound in operator norm. -/
private lemma clm_bound {d : E → ℝ → E →L[ℝ] ℝ} {z : E}
    (hd : ∀ v : E, ∃ B : ℝ → ℝ, Integrable B noise ∧
      ∀ᶠ w in 𝓝 z, ∀ y, ‖d w y v‖ ≤ B y) :
    ∃ B : ℝ → ℝ, Integrable B noise ∧ ∀ᶠ w in 𝓝 z, ∀ y, ‖d w y‖ ≤ B y := by
  let b := finBasis ℝ E
  choose B hB he using fun i => hd (b i)
  refine ⟨fun y => ∑ i, B i y * ‖(b.coord i).toContinuousLinearMap‖,
    integrable_finset_sum _ (fun i _ => (hB i).mul_const _), ?_⟩
  filter_upwards [eventually_all.mpr he] with w hw y
  rw [clm_decomposition b (d w y)]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hw i y) (norm_nonneg _)

variable {U : Set E} {f : E → ℝ → ℝ}

private def df (f : E → ℝ → ℝ) (z : E) (y : ℝ) :=
  fderiv ℝ (fun w => f w y) z

private lemma has_integral (hf : GaussianExpr U f) (ho : IsOpen U) {z : E} (hz : z ∈ U) :
    Integrable (df f z) noise ∧
    HasFDerivAt (fun w => ∫ y, f w y ∂noise) (∫ y, df f z y ∂noise) z := by
  have hcont : Continuous (df f z) := by
    apply clm_continuous
    intro v
    obtain ⟨g,hg,hg'⟩ := hf.direction ho v
    exact (hg.continuous hz).congr fun y => (hg' z hz y).symm
  have hd : ∀ v : E, ∃ B : ℝ → ℝ, Integrable B noise ∧
      ∀ᶠ w in 𝓝 z, ∀ y, ‖df f w y v‖ ≤ B y := by
    intro v
    obtain ⟨g,hg,hg'⟩ := hf.direction ho v
    obtain ⟨B,hB,h⟩ := (hg.growth ho).dominates hz
    refine ⟨B,hB,?_⟩
    filter_upwards [h,ho.mem_nhds hz] with w hw hw' y
    unfold df
    rw [hg' w hw' y]
    exact hw y
  obtain ⟨B,hB,h⟩ := clm_bound hd
  have ht : {w | w ∈ U ∧ ∀ y, ‖df f w y‖ ≤ B y} ∈ 𝓝 z :=
    inter_mem (ho.mem_nhds hz) h
  refine ⟨hB.mono' hcont.aestronglyMeasurable (ae_of_all _ h.self_of_nhds),?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=f) (F':=df f) ht
    ?_ ?_ hcont.aestronglyMeasurable (ae_of_all _ fun y w hw => hw.2 y) hB
    (ae_of_all _ fun y w hw => (hf.diff ho hw.1 y).hasFDerivAt)
  · filter_upwards [ho.mem_nhds hz] with w hw
    exact (hf.continuous hw).aestronglyMeasurable
  · obtain ⟨A,hA,ha⟩ := (hf.growth ho).dominates hz
    exact hA.mono' (hf.continuous hz).aestronglyMeasurable (ae_of_all _ ha.self_of_nhds)

private lemma integral_diff (hf : GaussianExpr U f) (ho : IsOpen U) :
    DifferentiableOn ℝ (fun z => ∫ y, f z y ∂noise) U :=
  fun _ hz => (hf.has_integral ho hz).2.differentiableAt.differentiableWithinAt

/-- Smooth parameter dependence of Gaussian expectations in the differential algebra. -/
theorem integral_smooth (hf : GaussianExpr U f) (ho : IsOpen U) :
    ContDiffOn ℝ ∞ (fun z => ∫ y, f z y ∂noise) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => exact contDiffOn_zero.mpr (hf.integral_diff ho).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨hf.integral_diff ho,by simp,contDiffOn_clm_apply.mpr ?_⟩
    intro v
    obtain ⟨g,hg,hg'⟩ := hf.direction ho v
    refine (ih hg).congr fun z hz => ?_
    obtain ⟨hint,hder⟩ := hf.has_integral ho hz
    rw [hder.fderiv,ContinuousLinearMap.integral_apply hint v]
    exact integral_congr_ae (ae_of_all _ fun y => hg' z hz y)

end MMSE.Sampling.GaussianExpr
