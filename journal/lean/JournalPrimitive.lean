import LocalContour

/-! # Lemma 7.1 in one statement

`LocalContour.lean` is an unchanged copy of the file in `verification/full` of the public release.
Here `prim F n` is `Ψ_n`, and `Regular F n` says that `d_n = 0`. -/
noncomputable section
open Filter Set Metric
open scoped Topology
namespace MMSE.Low.Primitive

variable {F : ℂ → ℂ → ℂ} {U : Set ℂ}

theorem Region.primitive_bounds {l : Filter ℝ} [l.NeBot] (H : Region F U) (hl : l ≤ 𝓝[>] 0)
    (hf : OrderFlat l F) (he : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), F p.1 (-p.2) = F p.1 p.2)
    (hc : IsPreconnected U) :
    (∀ n, layer F n 0 - deriv (prim F n) 0 = 0 ∧ prim F n 0 = 0) ∧
    ∀ V ⊆ U, IsCompact V → ∃ C ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∀ z ∈ V, ∀ n : ℕ,
      ‖prim F n z‖ + ‖deriv (prim F n) z‖ ≤ C * B^n := by
  have hr := H.order_regular hl hf
  refine ⟨fun n => ⟨sub_eq_zero.mpr (show deriv (prim F n) 0 = layer F n 0 from hr n).symm,
    prim_zero_local he n⟩, fun V hV hk => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := hk.exists_cthickening_subset_open H.isOpen hV
  obtain ⟨B, hB, C, hC, hb⟩ := H.compact_bound_local hr he hc hsub hk.cthickening
  refine ⟨max 1 (C + C/δ), le_max_left _ _, max 1 B, le_max_left _ _, fun z hz n => ?_⟩
  have hball : closedBall z δ ⊆ cthickening δ V := closedBall_subset_cthickening hz δ
  have h₁ := hb z (hball (mem_closedBall_self hδ.le)) n
  have h₂ : ‖deriv (prim F n) z‖ ≤ C * B^n / δ := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      (((H.prim_diff n).mono (hball.trans hsub)).mono closure_ball_subset_closedBall).diffContOnCl
      fun w hw => hb w (hball (sphere_subset_closedBall hw)) n
  calc
    _ ≤ C * B^n + C * B^n / δ := add_le_add h₁ h₂
    _ = (C + C/δ) * B^n := by ring
    _ ≤ _ := mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hB.le (le_max_right _ _) n)
      (by positivity) (le_trans zero_le_one (le_max_left _ _))

#print axioms Region.primitive_bounds
end MMSE.Low.Primitive
