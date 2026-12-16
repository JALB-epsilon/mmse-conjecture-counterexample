import MRunRisk

/-! # Convexity across runs and equality in the MMSE bound -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d δ a b h t u : ℝ} {n m i j k : ℕ}

namespace Runs
variable (J : Runs μ d δ)
include J

lemma block_value (z : Start μ d) (s : ℝ) :
    blockMM (J.sites z) (mass μ) s = mass μ z.val*total s d (J.size z) := by
  rw [block_scale (units_pos _) (J.sep.positive J.pos z.property.1)
    (fun x hx => by rw [J.uniform z hx,units,mul_one]),sites,total_at]

lemma revealed_int (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    Integrable (J.revealed s) := by
  haveI := J.countable
  have hm : Measurable (J.revealed s) := by
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Start μ d)))
      (f:=fun A y => ∑ z ∈ A, blockRisk (J.sites z) (mass μ) s y)
    · exact fun A => Finset.measurable_sum _ (fun _ _ => block_meas _ _ _)
    exact tendsto_pi_nhds.mpr fun y => (J.allocation hi s y).1.hasSum
  apply (risk_int hi s).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (J.revealed_nn _ _)]
    exact (J.allocation hi s y).2.1

lemma revealed_terms (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    HasSum (fun z : Start μ d => mass μ z.val*total s d (J.size z)) (∫ y, J.revealed s y) := by
  haveI := J.countable
  let F := fun z y => blockRisk (J.sites z) (mass μ) s y
  have hs : HasSum (fun z => ∫ y, F z y) (∫ y, J.revealed s y) := by
    refine hasSum_integral_of_dominated_convergence (F:=F) F
      (fun z => (block_meas _ _ _).aestronglyMeasurable)
      (fun z => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => (J.allocation hi s y).1) (J.revealed_int hi s)
      (ae_of_all _ fun y => (J.allocation hi s y).1.hasSum)
    exact le_of_eq (by rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F z y from
      block_nn (J.weights_pos z) _ _)])
  exact hs.congr_fun fun z => (J.block_value z s).symm

theorem jensen (hi : Integrable (fun x : ℝ => x^2) μ)
    (hm : 0 < m) (hw : 1-weight μ δ = (m:ℝ)⁻¹) (s : ℝ) :
    (m:ℝ)⁻¹*total s d m ≤ ∫ y, J.revealed s y := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  have ha := (J.normalized.mul_right (slopeAt s d m)).add (J.start_sum.mul_right (intercept s d m))
  have hb : (1:ℝ)*slopeAt s d m+(1-weight μ δ)*intercept s d m = (m:ℝ)⁻¹*total s d m := by
    rw [hw,intercept]
    field_simp
    ring
  rw [←hb]
  refine hasSum_le (fun z => ?_) ha (J.revealed_terms hi s)
  exact (show _ = mass μ z.val*(slopeAt s d m*J.size z+intercept s d m) by ring).trans_le
    (mul_le_mul_of_nonneg_left (supporting J.pos s _ _) (mass_nonneg _ _))

lemma single_run (hi : Integrable (fun x : ℝ => x^2) μ)
    (hm : 0 < m) (hw : 1-weight μ δ = (m:ℝ)⁻¹)
    (he : mmse μ s ≤ (m:ℝ)⁻¹*total s d m) :
    ∃ z : Start μ d, ∀ u : Start μ d, u = z := by
  obtain ⟨y,hy⟩ := tight_integral (J.revealed_int hi s) (risk_int hi s)
    (fun y => (J.allocation hi s y).2.1) (he.trans (J.jensen hi hm hw s))
  have hn : Nonempty (Start μ d) := by
    by_contra h
    haveI := not_nonempty_iff.mp h
    simpa using J.normalized.tsum_eq
  obtain ⟨z⟩ := hn
  exact ⟨z,fun u => J.revealed_equal hi hy u z⟩

lemma uniform_law (hi : Integrable (fun x : ℝ => x^2) μ)
    (hm : 0 < m) (hw : 1-weight μ δ = (m:ℝ)⁻¹)
    (he : mmse μ s ≤ (m:ℝ)⁻¹*total s d m) :
    ∃ a : ℝ, μ.support = ↑(grid a d m) ∧ ∀ x ∈ μ.support, mass μ x = (m:ℝ)⁻¹ := by
  obtain ⟨z,hz⟩ := J.single_run hi hm hw he
  have hp := J.start_sum.tsum_eq
  rw [tsum_eq_single z (fun u hu => False.elim (hu (hz u))),hw] at hp
  have ht := J.normalized.tsum_eq
  rw [tsum_eq_single z (fun u hu => False.elim (hu (hz u))),hp,inv_mul_eq_one₀
    (by positivity : (m:ℝ) ≠ 0)] at ht
  have hl : J.size z = m := by exact_mod_cast ht.symm
  have hS : μ.support = ↑(J.sites z) := by
    ext x
    refine ⟨fun hx => ?_,J.subset z⟩
    obtain ⟨u,hu⟩ := J.locate hx
    simpa only [hz u] using hu
  exact ⟨z.val,by rw [hS,sites,hl],fun x hx => (J.uniform z (x:=x) (by rw [hS] at hx;exact hx)).trans hp⟩

end Runs


end MMSE
