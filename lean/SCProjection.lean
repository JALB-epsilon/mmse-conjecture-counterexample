import HFinite
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Dimension of the exceptional set for analytic sampling -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Sampling

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D k : ℕ}

/-- Near a simple zero in the scalar variable, differences of roots are controlled
by differences of parameters. Direct strict differentiation suffices. -/
private lemma simple_roots {G : P × ℝ → ℝ} {z : P × ℝ}
    (hG : ContDiffAt ℝ 1 G z) (hd : deriv (fun t => G (z.1, t)) z.2 ≠ 0) :
    ∃ C : ℝ≥0, ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W, G u = 0 → G v = 0 →
      dist u.2 v.2 ≤ C * dist u.1 v.1 := by
  let L := fderiv ℝ G z
  have hL : HasStrictFDerivAt G L z := hG.hasStrictFDerivAt one_ne_zero
  let a := L (0, 1)
  have had : HasDerivAt (fun t => G (z.1, t)) a z.2 :=
    hL.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (had.deriv ▸ hd)
  let ε : ℝ≥0 := ⟨‖a‖ / 2, by positivity⟩
  have he : 0 < ε := NNReal.coe_pos.mp (show (0 : ℝ) < ‖a‖ / 2 by positivity)
  obtain ⟨W, hW, hw⟩ := hL.approximates_deriv_on_nhds (.inr he)
  refine ⟨⟨(‖a‖ + 2 * ‖L‖) / ‖a‖, by positivity⟩, W, hW, ?_⟩
  intro u hu v hv hgu hgv
  have h := hw u hu v hv
  rw [hgu, hgv, sub_zero, zero_sub, norm_neg] at h
  have h' : ‖u - v‖ ≤ ‖u.1 - v.1‖ + ‖u.2 - v.2‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hvary : (u.2 - v.2) • a = L (u - v) - L (u.1 - v.1, 0) := by
    rw [← map_sub, show a = L (0, 1) from rfl, ← map_smul]
    congr 1
    ext <;> simp
  have hp := L.le_opNorm (u.1 - v.1, 0)
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at hp
  have hbound := (norm_sub_le _ _).trans
    (add_le_add (h.trans (mul_le_mul_of_nonneg_left h' ε.coe_nonneg)) hp)
  rw [← hvary, norm_smul] at hbound
  change _ ≤ ‖a‖ / 2 * _ + _ at hbound
  rw [dist_eq_norm_sub, dist_eq_norm_sub, NNReal.coe_mk, div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [hbound]

variable {E : Type*} [MetricSpace E]

omit [NormedSpace ℝ P] in
/-- Both projections of a graph can be handled on the graph itself. The first
projection has a Lipschitz inverse on its image, and the second is Lipschitz. -/
private lemma dimH_projection {S : Set (P × E)} {C : ℝ≥0}
    (hC : ∀ u ∈ S, ∀ v ∈ S, dist u.2 v.2 ≤ C * dist u.1 v.1) :
    dimH (Prod.snd '' S) ≤ dimH (univ : Set P) := by
  have h₁ : AntilipschitzWith (max 1 C) (fun x : S => x.val.1) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [Subtype.dist_eq, Prod.dist_eq, NNReal.coe_max, NNReal.coe_one,
      max_mul_of_nonneg _ _ dist_nonneg, one_mul]
    exact max_le_max le_rfl (hC x x.property y y.property)
  have h₂ : LipschitzWith (1 * 1) (fun x : S => x.val.2) :=
    LipschitzWith.prod_snd.comp (LipschitzWith.subtype_val S)
  rw [image_eq_range]
  exact h₂.dimH_range_le.trans
    ((h₁.le_dimH_image univ).trans (dimH_mono (subset_univ _)))

/-- The dimension bound is local, using second countability for the reduction
to a countable union of graphs. -/
private lemma dimH_projection_local [FiniteDimensional ℝ P] [SecondCountableTopology E]
    {S : Set (P × E)}
    (h : ∀ z ∈ S, ∃ C : ℝ≥0, ∃ T ∈ 𝓝[S] z,
      ∀ u ∈ T, ∀ v ∈ T, dist u.2 v.2 ≤ C * dist u.1 v.1) :
    dimH (Prod.snd '' S) ≤ Module.finrank ℝ P := by
  choose! C T hT hC using h
  obtain ⟨A, hAS, hA, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hT
  refine (dimH_mono (image_mono hcov)).trans ?_
  rw [image_iUnion₂, dimH_bUnion hA, ← Real.dimH_univ_eq_finrank]
  exact iSup₂_le fun z hz => dimH_projection (hC z (hAS hz))

private def stratum (U : Set P) (F : P → ℝ → ℝ) (n : Fin k → ℕ) : Set (P × (Fin k → ℝ)) :=
  {z | z.1 ∈ U ∧ ∀ i, 0 < z.2 i ∧
    iteratedDeriv (n i) (F z.1) (z.2 i) = 0 ∧
    iteratedDeriv (n i + 1) (F z.1) (z.2 i) ≠ 0}

/-- Fix the orders of all sampled zeros. The resulting set of sample tuples
has Hausdorff dimension at most that of the parameter space. -/
private theorem dimH_stratum [FiniteDimensional ℝ P] {U : Set P} {F : P → ℝ → ℝ}
    (hC : ∀ n : ℕ, ∀ p ∈ U, ∀ s : ℝ, 0 < s →
      ContDiffAt ℝ 1 (fun z : P × ℝ => iteratedDeriv n (F z.1) z.2) (p, s))
    (n : Fin k → ℕ) :
    dimH (Prod.snd '' stratum U F n) ≤ Module.finrank ℝ P := by
  apply dimH_projection_local
  intro z hz
  let coord (i : Fin k) (u : P × (Fin k → ℝ)) := (u.1, u.2 i)
  let G (i : Fin k) (x : P × ℝ) := iteratedDeriv (n i) (F x.1) x.2
  have h : ∀ i, ∃ C : ℝ≥0, ∃ W ∈ 𝓝 (coord i z), ∀ u ∈ W, ∀ v ∈ W,
      G i u = 0 → G i v = 0 → dist u.2 v.2 ≤ C * dist u.1 v.1 := by
    intro i
    apply simple_roots (hC (n i) z.1 hz.1 (z.2 i) (hz.2 i).1)
    simpa only [iteratedDeriv_succ] using (hz.2 i).2.2
  choose C W hW hCW using h
  have hn : (⋂ i, coord i ⁻¹' W i) ∈ 𝓝 z := by
    refine iInter_mem.mpr fun i => ContinuousAt.preimage_mem_nhds ?_ (hW i)
    unfold coord
    fun_prop
  refine ⟨Finset.univ.sup C, _, inter_mem_nhdsWithin _ hn, ?_⟩
  intro u hu v hv
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  have hi : C i ≤ Finset.univ.sup C := Finset.le_sup (Finset.mem_univ i)
  exact (hCW i (coord i u) (mem_iInter.mp hu.2 i) (coord i v) (mem_iInter.mp hv.2 i)
    (hu.1.2 i).2.1 (hv.1.2 i).2.1).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hi) dist_nonneg)

/-- A zero of a nontrivial analytic slice has a finite positive order. -/
private lemma root_order {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticOnNhd ℝ f (Ioi 0))
    (hne : ∃ s > 0, f s ≠ 0) (hx : 0 < x) (hfx : f x = 0) :
    ∃ n, iteratedDeriv n f x = 0 ∧ iteratedDeriv (n + 1) f x ≠ 0 := by
  by_contra! h
  have hall : ∀ n, iteratedDeriv n f x = 0 := by
    intro n
    induction n with
    | zero => simpa using hfx
    | succ n ih => exact h n ih
  have htop : analyticOrderAt f x = ⊤ :=
    ENat.eq_top_iff_forall_ge.mpr fun n =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf x hx)).mpr fun i _ => hall i
  obtain ⟨s, hs, hne⟩ := hne
  exact hne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi hx
    (analyticOrderAt_eq_top.mp htop) hs)

/-- For analytic slices with jointly continuously differentiable scalar derivatives,
the set of sample tuples that annihilate some nonzero slice has dimension at most
the dimension of the parameter space. Pointwise smoothness suffices on any parameter set. -/
theorem exceptional_dimH [FiniteDimensional ℝ P] {U : Set P} {F : P → ℝ → ℝ}
    (ha : ∀ p ∈ U, AnalyticOnNhd ℝ (F p) (Ioi 0))
    (hC : ∀ n : ℕ, ∀ p ∈ U, ∀ s : ℝ, 0 < s →
      ContDiffAt ℝ 1 (fun z : P × ℝ => iteratedDeriv n (F z.1) z.2) (p, s)) :
    dimH {x : Fin k → ℝ | (∀ i, 0 < x i) ∧
      ∃ p ∈ U, (∃ s > 0, F p s ≠ 0) ∧ ∀ i, F p (x i) = 0} ≤ Module.finrank ℝ P := by
  refine (dimH_mono (t := ⋃ n : Fin k → ℕ, Prod.snd '' stratum U F n) ?_).trans ?_
  · rintro x ⟨hx, p, hp, hne, hz⟩
    choose n hn using fun i => root_order (ha p hp) hne (hx i) (hz i)
    exact mem_iUnion.mpr ⟨n, (p, x), ⟨hp, fun i => ⟨hx i, hn i⟩⟩, rfl⟩
  · rw [dimH_iUnion]
    exact iSup_le (dimH_stratum hC)

/-- With more samples than parameters, the exceptional tuples have Lebesgue measure zero. -/
theorem exceptional_null_of_finrank_lt [FiniteDimensional ℝ P] {U : Set P} {F : P → ℝ → ℝ}
    (hk : Module.finrank ℝ P < k)
    (ha : ∀ p ∈ U, AnalyticOnNhd ℝ (F p) (Ioi 0))
    (hC : ∀ n : ℕ, ∀ p ∈ U, ∀ s : ℝ, 0 < s →
      ContDiffAt ℝ 1 (fun z : P × ℝ => iteratedDeriv n (F z.1) z.2) (p, s)) :
    volume {x : Fin k → ℝ | (∀ i, 0 < x i) ∧
      ∃ p ∈ U, (∃ s > 0, F p s ≠ 0) ∧ ∀ i, F p (x i) = 0} = 0 := by
  rw [← hausdorffMeasure_pi_real, Fintype.card_fin, ← NNReal.coe_natCast]
  apply hausdorffMeasure_of_dimH_lt
  rw [ENNReal.coe_natCast]
  exact (exceptional_dimH ha hC).trans_lt (by exact_mod_cast hk)

/-- Euclidean parameter version of the finite sampling theorem. -/
theorem exceptional_null {U : Set (Fin D → ℝ)} {F : (Fin D → ℝ) → ℝ → ℝ}
    (hk : D < k)
    (ha : ∀ p ∈ U, AnalyticOnNhd ℝ (F p) (Ioi 0))
    (hC : ∀ n : ℕ, ∀ p ∈ U, ∀ s : ℝ, 0 < s →
      ContDiffAt ℝ 1 (fun z : (Fin D → ℝ) × ℝ => iteratedDeriv n (F z.1) z.2) (p, s)) :
    volume {x : Fin k → ℝ | (∀ i, 0 < x i) ∧
      ∃ p ∈ U, (∃ s > 0, F p s ≠ 0) ∧ ∀ i, F p (x i) = 0} = 0 :=
  exceptional_null_of_finrank_lt (by rwa [Module.finrank_fin_fun]) ha hC

open scoped ContDiff

/-- Differentiating a smooth family in its scalar variable preserves joint smoothness. -/
theorem smooth_scalar_derivs {F : P → ℝ → ℝ} {z : P × ℝ}
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) z) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun u : P × ℝ => iteratedDeriv n (F u.1) u.2) z := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    let g := fun u : P × ℝ => iteratedDeriv n (F u.1)
    have hg : ContDiffAt ℝ ∞ (Function.uncurry g) (z, z.2) :=
      ih.comp (z, z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hd := hg.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)
    simp only [iteratedDeriv_succ]
    exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- Joint smoothness on an open parameter domain implies the derivative hypotheses
of the sampling theorem. -/
theorem exceptional_null_of_smooth [FiniteDimensional ℝ P] {U : Set P} {F : P → ℝ → ℝ}
    (hk : Module.finrank ℝ P < k) (hU : IsOpen U)
    (ha : ∀ p ∈ U, AnalyticOnNhd ℝ (F p) (Ioi 0))
    (hC : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ Ioi 0)) :
    volume {x : Fin k → ℝ | (∀ i, 0 < x i) ∧
      ∃ p ∈ U, (∃ s > 0, F p s ≠ 0) ∧ ∀ i, F p (x i) = 0} = 0 := by
  apply exceptional_null_of_finrank_lt hk ha
  intro n p hp s hs
  have hz : U ×ˢ Ioi 0 ∈ 𝓝 (p, s) := (hU.prod isOpen_Ioi).mem_nhds ⟨hp, hs⟩
  exact (smooth_scalar_derivs (hC.contDiffAt hz) n).of_le (by simp)

end Sampling

end MMSE
