import ULRisk

/-! # A counterexample from a convergent sequence of paired clouds -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace CloudLimit

variable {P Q : ℕ → Cloud} {C M β x ε s y : ℝ} {v f : ℝ → ℝ}

lemma equal_total (hP : Bounds P C) (hQ : Bounds Q C)
    (ht : ∀ n, (P n).total = (Q n).total) : total P = total Q :=
  tendsto_nhds_unique_of_eventuallyEq hP.total_limit hQ.total_limit (Eventually.of_forall ht)

lemma atom_gap (hP : Bounds P C) (hQ : Bounds Q C) (hb : 0 < β) (he : 0 < ε)
    (hg : ∀ n, ∀ y, (Q n).w y + ε ≤ (P n).w x) (y : ℝ) :
    law Q β {y} < law P β {x} := by
  have h := le_of_tendsto_of_tendsto' ((hQ.point y).add_const ε) (hP.point x)
    (fun n => hg n y)
  have hlt := (lt_add_of_pos_right (weight Q y) he).trans_le h
  rw [law_singleton,law_singleton]
  rw [lt_iff_not_ge, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb.le (hQ.nn y))]
  exact (mul_lt_mul_of_pos_left hlt hb).not_ge

lemma not_congruent (hP : Bounds P C) (hQ : Bounds Q C) (hb : 0 < β) (he : 0 < ε)
    (hg : ∀ n, ∀ y, (Q n).w y + ε ≤ (P n).w x) :
    ¬ congruent (law P β) (law Q β) := by
  rintro ⟨b,η,_,hm⟩
  let f := fun z : ℝ => b + η*z
  have h := atom_gap hP hQ hb he hg (f x)
  apply h.not_ge
  rw [hm, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  exact measure_mono (singleton_subset_iff.mpr (mem_preimage.mpr (mem_singleton _)))

lemma identical_risk (hP : Bounds P C) (hQ : Bounds Q C) (hb : 0 < β)
    [IsProbabilityMeasure (law P β)] [IsProbabilityMeasure (law Q β)]
    (hv : ∀ t : ℝ, Tendsto (fun n => (P n).profile t - (Q n).profile t) atTop (𝓝 0))
    (s : ℝ) (hs : 0 < s) : mmse (law P β) s = mmse (law Q β) s := by
  have ht := (hP.profile_limit hb (Real.log s)).sub (hQ.profile_limit hb (Real.log s))
  have hz := (hv (Real.log s)).const_mul β
  have heq := tendsto_nhds_unique_of_eventuallyEq ht hz
    (Eventually.of_forall fun _ => (mul_sub _ _ _).symm)
  rw [Real.exp_log hs,mul_zero,sub_eq_zero] at heq
  exact mul_left_cancel₀ hs.ne' heq

end CloudLimit

open CloudLimit

/-- A countable union of finite clouds carries the limiting laws. The topological
supports can have additional accumulation points. -/
theorem countable_counterexample_of_sequence {P Q : ℕ → Cloud} {C x ε : ℝ} (he : 0 < ε)
    (hP : ∀ n, (P n).Extends (P (n+1))) (hQ : ∀ n, (Q n).Extends (Q (n+1)))
    (ht : ∀ n, (P n).total = (Q n).total)
    (hm : ∀ n, (P n).total ≤ C)
    (h2 : ∀ n, (P n).moment 2 ≤ C ∧ (Q n).moment 2 ≤ C)
    (hg : ∀ n, ∀ y, (Q n).w y + ε ≤ (P n).w x)
    (hv : ∀ t : ℝ, Tendsto (fun n => (P n).profile t - (Q n).profile t) atTop (𝓝 0)) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  have p : Bounds P C := ⟨hP,hm,fun n => (h2 n).1⟩
  have q : Bounds Q C := ⟨hQ,fun n => (ht n).symm.trans_le (hm n),fun n => (h2 n).2⟩
  let β := (total P)⁻¹
  have hb : 0 < β := inv_pos.mpr p.total_pos
  have hβ : β * total P = 1 := inv_mul_cancel₀ p.total_pos.ne'
  haveI hp := p.probability hb hβ
  haveI hq := q.probability hb (by rw [← equal_total p q ht]; exact hβ)
  obtain ⟨A,hA,ha⟩ := p.carried β
  obtain ⟨B,hB,hb'⟩ := q.carried β
  exact ⟨law P β,law Q β,hp,hq,p.square_integrable hb,q.square_integrable hb,
    identical_risk p q hb hv,not_congruent p q hb he hg,A,B,hA,hB,ha,hb'⟩

theorem counterexample_of_sequence {P Q : ℕ → Cloud} {C x ε : ℝ} (he : 0 < ε)
    (hP : ∀ n, (P n).Extends (P (n+1))) (hQ : ∀ n, (Q n).Extends (Q (n+1)))
    (ht : ∀ n, (P n).total = (Q n).total)
    (hm : ∀ n, (P n).total ≤ C)
    (h2 : ∀ n, (P n).moment 2 ≤ C ∧ (Q n).moment 2 ≤ C)
    (hg : ∀ n, ∀ y, (Q n).w y + ε ≤ (P n).w x)
    (hv : ∀ t : ℝ, Tendsto (fun n => (P n).profile t - (Q n).profile t) atTop (𝓝 0)) :
    Counterexample := by
  obtain ⟨μ,ν,hμ,hν,hμ₂,hν₂,hv',hg',_⟩ :=
    countable_counterexample_of_sequence he hP hQ ht hm h2 hg hv
  exact ⟨μ,ν,hμ,hν,hμ₂,hν₂,hv',hg'⟩

end Inverse

end MMSE
