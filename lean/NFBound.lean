import NFTruncated

/-! # Uniform boundedness after removing the endpoint Gaussian -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Low

namespace Truncation

open Metric Primitive
variable {l : Filter ℝ} {F : ℂ → ℂ → ℂ} {U : Set ℂ}
variable {s : ℂ} {d C R B D K x y : ℝ} {n : ℕ}

lemma coefficient_bounds (hR : 0 < R) (h : Disk F (slice R) d C) (hd : 0 < d)
    (hC : 0 < C) (hr : ∀ n, Primitive.Regular F n) (hb : Bound F (slice R)) :
    ∃ B > 0, ∃ K > 0, ∃ D > 0, (∀ n : ℕ, ‖boundaryTerm F R n‖ ≤ K*B^n) ∧
      ∀ s : ℂ, ‖s‖ ≤ d/2 → ∀ z ∈ slice R, ∀ n : ℕ, ‖residual F n s z‖ ≤ D*B^n := by
  obtain ⟨E,hE,M,hM,hp⟩ := hb
  let B := max E d⁻¹
  have hB : 0 < B := hE.trans_le (le_max_left _ _)
  have hP (z : ℂ) (hz : z ∈ slice R) (n : ℕ) : ‖prim F n z‖ ≤ M*B^n :=
    enlarge hM.le hE.le (hp z hz n) le_rfl (le_max_left _ _)
  refine ⟨B,hB,2*M,by positivity,3*C + R*M*B,by positivity,?_,?_⟩
  · intro n
    refine (norm_sub_le _ _).trans ((add_le_add (hP _ (slice_mem right_mem_uIcc) n)
      (hP _ (slice_mem left_mem_uIcc) n)).trans_eq ?_)
    ring
  intro s hs z hz n
  have hT : ‖Primitive.tail F n s z‖ ≤ 2*C * B^n := enlarge (by positivity) (by positivity)
    (h.tail_bound hd hC hs hz n) le_rfl (le_max_right _ _)
  have hL : ‖layer F n z‖ ≤ C * B^n := enlarge hC.le (by positivity)
    (h.bound hd hz n) le_rfl (le_max_right _ _)
  rw [Primitive.residual, (hr n).deriv_eq]
  calc
    _ ≤ 2*C * B^n + (C * B^n + R * (M * B^(n+1))) := by
      refine (norm_sub_le _ _).trans (add_le_add hT ((norm_add_le _ _).trans (add_le_add hL ?_)))
      rw [norm_mul]
      exact mul_le_mul (slice_bound hR hz) (hP _ hz _) (norm_nonneg _) (by positivity)
    _ = _ := by ring


lemma normalized_growth (hD : 0 < D)
    (hb : ∀ z ∈ slice R, ∀ n : ℕ, ‖residual F n s z‖ ≤ D*B^n) :
    ∃ E ≥ 0, ∀ n, ‖normalized (residual F n) R s‖ ≤ E*B^n := by
  obtain ⟨M,hM⟩ := (slice_compact R).exists_bound_of_continuousOn
    (gauss_cont s).continuousOn
  refine ⟨max 1 M * D * |R - -R| / ‖gauss s R‖,by positivity,fun n => ?_⟩
  have h' (t : ℝ) (ht : t ∈ uIoc (-R) R) :
      ‖gauss s t * residual F n s t‖ ≤ max 1 M * (D*B^n) := by
    have hz := slice_mem (uIoc_subset_uIcc ht)
    rw [norm_mul]
    exact mul_le_mul ((hM _ hz).trans (le_max_right _ _)) (hb _ hz n)
      (norm_nonneg _) (by positivity)
  rw [normalized,norm_div]
  refine (div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_of_norm_le_const h')
    (norm_nonneg _)).trans_eq ?_
  ring


/-- Iterating a contractive recurrence eliminates the possibly very large
pointwise bound E. Only endpoint data then contribute to the uniform bound. -/
private lemma recurrence_bound {g a : ℕ → ℂ} {E : ℝ} (hE : 0 ≤ E)
    (hB : 0 < B) (hK : 0 < K) (hs : ‖s‖ * B ≤ 1/2)
    (hg : ∀ n, ‖g n‖ ≤ E*B^n) (ha : ∀ n, ‖a n‖ ≤ K*B^n)
    (he : ∀ n, g n = s * (g (n+1) + a (n+1))) : ‖g 0‖ ≤ K := by
  have hu (j : ℕ) (n : ℕ) : ‖g n‖ ≤ (K + E*(1/2)^j)*B^n := by
    induction j generalizing n with
    | zero =>
      rw [pow_zero,mul_one]
      exact (hg _).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hK.le) (by positivity))
    | succ j ih =>
      rw [he,norm_mul]
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (ih _) (ha _))) (norm_nonneg _)).trans ?_
      calc
        _ = (‖s‖*B) * ((K + E*(1/2)^j + K)*B^n) := by ring
        _ ≤ (1/2)*((K + E*(1/2)^j + K)*B^n) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by ring
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul E).const_add K
  simp only [mul_zero,add_zero] at hl
  refine ge_of_tendsto hl (Eventually.of_forall fun j => ?_)
  simpa only [pow_zero,mul_one] using hu j 0


theorem bounded [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hf : Flat l F)
    (he : ∀ s z, F s (-z) = F s z)
    (ha : ∀ t : ℝ, AnalyticAt ℂ (Function.uncurry F) (0,t)) (hR : 0 < R) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] (0:ℂ))
      (norm ∘ (fun s => normalized F R s - normalized F R 0)) := by
  obtain ⟨U,H,hc,hU⟩ := region_of_real ha
  have hr := H.regular hl hf
  have hb := H.compact_bound hr he hc (hU R) (slice_compact R)
  obtain ⟨d,hd,C,hC,h⟩ := compact_disk (slice_compact R) (fun z hz => H.analytic z (hU R hz))
  obtain ⟨B,hB,K,hK,D,hD,hb₁,hb₂⟩ := coefficient_bounds hR h hd hC hr hb
  refine ⟨K + ‖normalized F R 0‖,eventually_map.mpr ?_⟩
  have hδ : 0 < min (d/2) (1/2/B) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 hδ)]
    with s hn hs
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp (mem_closedBall_zero_iff.mp hs)
  obtain ⟨E,hE,hg⟩ := normalized_growth hD (hb₂ s hs₁)
  refine norm_sub_le_of_le ?_ le_rfl
  rw [← normalized_zero h hd hs₁]
  exact recurrence_bound (g:=fun n => normalized (residual F n) R s)
    hE hB hK ((le_div_iff₀ hB).mp hs₂) hg hb₁
    (fun n => normalized_step h hd hC H (hU R) (hr n) hs₁ hn)

end Truncation

end Low

end MMSE
