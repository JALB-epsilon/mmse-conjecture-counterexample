import HPLResidual

/-! # The first nonzero power of a finite-law MMSE difference -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Low Low.Primitive

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

namespace Low.Primitive

variable {A B : Model}

theorem some_discrepancy (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (hn : ¬ congruent μ ν) (ha : Realizes μ A) (hb : Realizes ν B) :
    ∃ j : ℕ, discrepancy A B j ≠ 0 := by
  by_contra! h
  refine hn (finite_flat hμ hν (l := 𝓝[>] 0) le_rfl (fun n => ?_))
  obtain ⟨c,hc,ht⟩ := real_order_limit (n := n) ha hb
    (fun i _ => (discrepancy_zero A B i).mp (h i))
  have hc' : c = 0 := by exact_mod_cast hc.trans (h n)
  rwa [hc'] at ht

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Any detected discrepancy gives an upper bound on the order of the leading power. -/
theorem leading_le (ha : Realizes μ A) (hb : Realizes ν B) {N : ℕ}
    (hN : discrepancy A B N ≠ 0) :
    ∃ j ≤ N, ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^j) (𝓝[>] 0) (𝓝 c) := by
  classical
  have h : ∃ j, discrepancy A B j ≠ 0 := ⟨N,hN⟩
  obtain ⟨c,hc,ht⟩ := real_order_limit (n := Nat.find h) ha hb
    (fun i hi => (discrepancy_zero A B i).mp (not_not.mp (Nat.find_min h hi)))
  refine ⟨Nat.find h, Nat.find_min' h hN, c, ?_, ht⟩
  intro he
  exact Nat.find_spec h (hc.symm.trans (by rw [he,Complex.ofReal_zero]))

lemma trivial_or_model (hμ : μ.support.Finite) :
    (∀ s, mmse μ s = 0) ∨ (0 < mmse μ 0 ∧ ∃ A, Realizes μ A) := by
  by_cases h : ∃ x ∈ μ.support, ∃ z ∈ μ.support, x < z
  · have ha := exists_centered_model hμ h
    obtain ⟨x,hx,z,hz,hxz⟩ := h
    exact Or.inr ⟨pos_input (finite_second hμ) hx hz hxz.ne 0,ha⟩
  · obtain ⟨x,hx⟩ := singleton_support h
    exact Or.inl (fun s => (mmse_block (finite_second hμ) hx (finite_mass hx) s).trans
      (singleton_value (finite_mass hx x (Finset.mem_singleton_self _)) s))

end Low.Primitive

/-- As the SNR tends to zero, the MMSE difference of noncongruent finite laws
has a nonzero leading coefficient at an integer power of the SNR. -/
theorem finite_leading (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (hn : ¬ congruent μ ν) :
    ∃ j : ℕ, ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^j) (𝓝[>] 0) (𝓝 c) := by
  by_cases he : mmse μ 0 = mmse ν 0
  · rcases trivial_or_model hμ with h | ⟨hp,A,ha⟩
    · rcases trivial_or_model hν with h' | ⟨hp,_⟩
      · exfalso
        apply hn
        exact finite_flat hμ hν (l := 𝓝[>] 0) le_rfl
          (fun n => by simpa only [h,h',sub_zero,zero_div] using
            (tendsto_const_nhds (x := (0:ℝ)) (f := (𝓝[>] (0:ℝ)))))
      · exact (hp.ne (by rw [← he,h])).elim
    · rcases trivial_or_model hν with h' | ⟨_,B,hb⟩
      · exact (hp.ne (by rw [he,h'])).elim
      obtain ⟨N,hN⟩ := some_discrepancy hμ hν hn ha hb
      obtain ⟨j,_,h⟩ := leading_le ha hb hN
      exact ⟨j,h⟩
  · exact ⟨0,_, sub_ne_zero.mpr he, by
      simpa only [pow_zero, div_one] using (finite_limit_zero hμ).sub (finite_limit_zero hν)⟩

end MMSE
