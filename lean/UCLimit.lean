import UCWeight

/-! # Joint convergence of the scaled Mellin integrals -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

variable {h : ℝ} {n : ℕ}

namespace Pattern

def scaledIntegral (p : Pattern k d) (h N : ℝ) (ζ : ℂ) :=
  ∫ u : ℝ in Ioi 0, Mellin.wave ζ u * p.scaledGap h N u

def gateIntegral (h : ℝ) (ζ : ℂ) :=
  -(∫ u in (2:ℝ)..2*h, Mellin.wave ζ u)

lemma gateIntegral_eq (hh : 1 ≤ h) (ζ : ℂ) :
    gateIntegral h ζ =
      ∫ u : ℝ in Ioi 0, Mellin.wave ζ u * (gate 1 u - gate h u) := by
  let E := Ico (2 : ℝ) (2*h)
  have hsub : E ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le (by norm_num) hu.1
  have he : (fun u => Mellin.wave ζ u * (gate 1 u - gate h u)) =
      fun u => -(E.indicator (Mellin.wave ζ) u) := by
    funext u
    unfold E gate
    rcases lt_or_ge u 2 with hu|hu
    · rw [if_pos (by linarith), if_pos (by linarith), sub_self, mul_zero,
        Set.indicator_of_notMem (fun e => hu.not_ge e.1), neg_zero]
    by_cases e : u < 2*h
    · rw [if_neg (by linarith), if_pos e, zero_sub, mul_neg_one,
        Set.indicator_of_mem (mem_Ico.mpr ⟨hu, e⟩)]
    · rw [if_neg (by linarith), if_neg e, sub_zero, mul_zero,
        Set.indicator_of_notMem (fun a => e a.2), neg_zero]
  rw [he, integral_neg, setIntegral_indicator measurableSet_Ico,
    inter_eq_self_of_subset_right hsub, gateIntegral, intervalIntegral.integral_of_le
      (by linarith : (2:ℝ) ≤ 2*h), ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ico]

lemma scaledGap_limit (p : Pattern k d) (hh : 1 ≤ h) (hu : 0 < u)
    (h₁ : u ≠ 2) (h₂ : u ≠ 2*h) :
    Tendsto (fun N : ℝ => p.scaledGap h N u) atTop (𝓝 (gate 1 u - gate h u)) := by
  have h₀ := p.normalized_limit zero_lt_one hu (by simpa using h₁)
  simp only [one_mul] at h₀
  exact h₀.sub (p.normalized_limit (by linarith : 0 < h) hu h₂)

/-- The scaled integrals converge jointly in the central rarity scale and the
complex frequency. The frequency may approach its limit at any rate. -/
theorem scaledIntegral_limit (p : Pattern k d) (hh : 1 ≤ h)
    (hk : 2*(n+1)+1 ≤ k) (hz : |ζ.im| < n) :
    Tendsto (fun z : ℝ × ℂ => p.scaledIntegral h z.1 z.2)
      (atTop ×ˢ 𝓝 ζ) (𝓝 (gateIntegral h ζ)) := by
  obtain ⟨b, hb, hbound⟩ := p.weighted_domination hh hk
  have hζ : ∀ᶠ w : ℂ in 𝓝 ζ, |w.im| ≤ n :=
    Complex.continuous_im.abs.continuousAt.eventually (ge_mem_nhds hz)
  rw [gateIntegral_eq hh]
  unfold scaledIntegral
  refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
  · exact Eventually.of_forall fun z =>
      ((Mellin.wave_measurable z.2).mul (p.gap_measurable h z.1)).aestronglyMeasurable
  · filter_upwards [tendsto_fst.eventually hbound, tendsto_snd.eventually hζ]
      with z hN hw
    exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu => hN z.2 hw u hu
  · have h₁ : ∀ᵐ u : ℝ, u ≠ 2 := by simp [ae_iff]
    have h₂ : ∀ᵐ u : ℝ, u ≠ 2*h := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae h₁,
      ae_restrict_of_ae h₂] with u hu hu₁ hu₂
    exact (((Mellin.wave_continuous hu).tendsto ζ).comp tendsto_snd).mul
      ((p.scaledGap_limit hh hu hu₁ hu₂).comp tendsto_fst)

end Pattern

end Inverse

end MMSE
