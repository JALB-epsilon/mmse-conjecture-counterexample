import ADRegular

/-! # Separation of the two nearby priors and localization of their supports -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

open Sampling

lemma Chart.contains {p : Params → Triple ℝ} {z₀ z : Params} (A : Chart p z₀)
    {r : ℝ} {U : Set ℝ} (h : ∀ i, r*A.sites i z ∈ U) :
    (A.priorAt r z).support ⊆ U := by
  let x (i : Fin 3) := r*A.sites i z
  refine Subset.trans (b:=range x) ?_ (range_subset_iff.mpr h)
  apply Measure.support_subset_of_isClosed (finite_range x).isClosed
  change prior _ x (range x)ᶜ = 0
  rw [prior,Measure.finset_sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Measure.smul_apply,Measure.dirac_apply,indicator_of_notMem
      (show x i ∉ (range x)ᶜ from fun hn => hn (mem_range_self i)),smul_zero]

lemma Chart.nearby {p : Params → Triple ℝ} {z₀ : Params} (A : Chart p z₀)
    {U : Set ℝ} (hU : U ∈ 𝓝 0) {r : ℝ × Params → ℝ}
    (hr : Continuous r) (h₀ : r (0,z₀) = 0) :
    ∀ᶠ v in 𝓝 ((0:ℝ),z₀), (A.priorAt (r v) v.2).support ⊆ U := by
  suffices hh : ∀ᶠ v in 𝓝 ((0:ℝ),z₀), ∀ i, r v * A.sites i v.2 ∈ U from
    hh.mono fun v h => A.contains h
  refine eventually_all.mpr fun i => ?_
  have h : ContinuousAt (fun v : ℝ × Params => r v*A.sites i v.2) (0,z₀) :=
    hr.continuousAt.mul (((A.smooth i).continuousOn.continuousAt
      (A.openSet.mem_nhds A.mem)).comp (x:=((0:ℝ),z₀)) continuous_snd.continuousAt)
  exact h (by simpa only [h₀,zero_mul])

variable {x : Point} (A : Chart first (base x)) (B : Chart second (base x))

lemma different (h : Contact x) : ∃ s : ℝ, 0 < s ∧
    ∀ᶠ v in 𝓝 ((0:ℝ),base x), A.response v.2.1 v.2 s ≠ B.response 1 v.2 s := by
  obtain ⟨X,hX⟩ := A.model _ A.mem
  obtain ⟨Y,hY⟩ := B.model _ B.mem
  obtain ⟨s,hs,hd⟩ := h.measured rfl rfl X Y
  refine ⟨s,hs,?_⟩
  have ha := A.response_smooth (isOpen_univ.prod A.openSet) (Subset.refl _)
    (r:=fun v => v.2.1) (by fun_prop) hs
  have hb := B.response_smooth (isOpen_univ.prod B.openSet) (Subset.refl _)
    (r:=fun _ => 1) (by fun_prop) hs
  have hc : ContinuousAt (fun v : ℝ × Params =>
      A.response v.2.1 v.2 s - B.response 1 v.2 s) (0,base x) :=
    (ha.continuousOn.continuousAt ((isOpen_univ.prod A.openSet).mem_nhds
      ⟨mem_univ _,A.mem⟩)).sub
    (hb.continuousOn.continuousAt ((isOpen_univ.prod B.openSet).mem_nhds
      ⟨mem_univ _,B.mem⟩))
  have hn : A.response 1 (base x) s - B.response 1 (base x) s ≠ 0 := by
    rw [A.scaled X hX one_pos,B.scaled Y hY one_pos]
    simpa using sub_ne_zero.mpr hd
  exact (hc.eventually_ne hn).mono (fun _ hv => sub_ne_zero.mp hv)

lemma different_scaled {a s : ℝ} {z : Params} (ha : 0 < a) (hz : z ∈ domain A B)
    (he : A.response z.1 z s ≠ B.response 1 z s) :
    ¬congruent (A.priorAt (a*z.1) z) (B.priorAt a z) := by
  haveI := A.probability hz.1.1 (a*z.1)
  haveI := B.probability hz.1.2 a
  intro h
  have hh := congrFun (finite_invariant (A.exact_card hz.1.1 (mul_pos ha hz.2)).1 h) (s/a^2)
  rw [← A.as_law hz.1.1,← B.as_law hz.1.2,A.dilate z ha] at hh
  have hb := B.dilate z ha 1 (s/a^2)
  rw [mul_one] at hb
  rw [hb,mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')] at hh
  exact he (mul_left_cancel₀ (pow_ne_zero 2 ha.ne') hh)

end Design

end Three

end MMSE
