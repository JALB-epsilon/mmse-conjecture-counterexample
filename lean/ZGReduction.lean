import ZGCenter
import ZGCost
import ZGLimit

/-! # From finite-law MMSE asymptotics to the local Gaussian transform -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {s r : ℝ} {l : Filter ℝ} {A B : Model}
  {μ ν : Measure ℝ}

lemma local_error_integral (A B : Model) (hs : 0 < s) (hr : 0 < r) :
    (∫ t : ℝ in -r..r, gauss s t * error A B s t) =
      ↑(√s * (√(2*π) * (2*insideMM A.S A.p r s - 2*insideMM B.S B.p r s))) := by
  let F := (Icc (-r) r).indicator (fun t : ℝ => gauss s t * error A B s t)
  let G (A : Model) (y : ℝ) := insideRisk A.S A.p r s y + insideRisk A.S A.p r s (-y)
  have hscale : (∫ t : ℝ in -r..r, gauss s t * error A B s t) =
      ↑(√s) * ∫ y : ℝ, F (√s*y) := by
    have hp := Real.sqrt_pos.mpr hs
    rw [intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc,Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hp)]
    erw [Complex.real_smul,Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have hf (y : ℝ) : F (√s*y) = ↑(√(2*π)*(G A y-G B y)) := by
    dsimp only [F,G,insideRisk]
    by_cases hy : y ∈ band r s
    · have hy' := (band_neg r s y).mpr hy
      have he : √s*y ∈ Icc (-r) r := hy
      simp only [indicator_of_mem he,error_scaled A B hs,indicator_of_mem hy,indicator_of_mem hy']
    have hy' := mt (band_neg r s y).mp hy
    have he : √s*y ∉ Icc (-r) r := hy
    simp [indicator_of_notMem he,indicator_of_notMem hy,indicator_of_notMem hy']
  have hi (A : Model) : Integrable (G A) :=
    (inside_int A.mass_pos r s).add (inside_int A.mass_pos r s).comp_neg
  have hg (A : Model) : (∫ y, G A y) = 2 * insideMM A.S A.p r s := by
    dsimp only [G,insideMM]
    rw [integral_add (inside_int A.mass_pos r s) (inside_int A.mass_pos r s).comp_neg,
      integral_neg_eq_self,two_mul]
  rw [hscale]
  simp only [hf]
  erw [integral_complex_ofReal,integral_const_mul,integral_sub (hi A) (hi B),hg,hg,
    ← Complex.ofReal_mul]

lemma flat_of_realizes (ha : Realizes μ A) (hb : Realizes ν B)
    (hl : l ≤ 𝓝[>] 0)
    (hf : ∀ n : ℕ, Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^n) l (𝓝 0)) :
    Flat l (error A B) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  intro n
  have ht := (hf n).sub (((negligible_complement A.mass_pos hr n).sub
    (negligible_complement B.mass_pos hr n)).mono_left hl)
  rw [sub_zero,sub_zero] at ht
  let g (s : ℝ) := (insideMM A.S A.p r s - insideMM B.S B.p r s)/s^n
  have hg : Tendsto g l (𝓝 0) := by
    refine ht.congr fun s => ?_
    dsimp only [g]
    rw [ha.2,hb.2]
    ring
  have hsqrt : Tendsto (fun s : ℝ => √s) l (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left (hl.trans nhdsWithin_le_nhds)
  have he := (hsqrt.mul ((hg.const_mul 2).const_mul (√(2*π)))).ofReal
  rw [zero_mul,Complex.ofReal_zero] at he
  refine he.congr' ?_
  filter_upwards [hl self_mem_nhdsWithin] with s hs
  rw [local_error_integral A B hs hr]
  dsimp only [g]
  push_cast
  ring


variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma centered_of_ne_zero (hμ : μ.support.Finite) (h : mmse μ 0 ≠ 0) :
    ∃ A : Model, Realizes μ A := by
  apply exists_centered_model hμ
  by_contra hn
  obtain ⟨a,ha⟩ := singleton_support hn
  apply h
  rw [mmse_block (finite_second hμ) ha (finite_mass ha),
    singleton_value (finite_mass ha a (Finset.mem_singleton_self a))]

private lemma singleton_of_zero (hμ : μ.support.Finite) (h : mmse μ 0 = 0) :
    ∃ a : ℝ, μ.support = ↑({a} : Finset ℝ) := by
  apply singleton_support
  rintro ⟨x,hx,y,hy,hxy⟩
  exact (pos_input (finite_second hμ) hx hy hxy.ne 0).ne' h

/-- Finite laws reduce to centered models after separating the zero-variance case. -/
theorem finite_reduction (hμ : μ.support.Finite) (hν : ν.support.Finite)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (hf : ∀ n : ℕ, Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^n) l (𝓝 0))
    (step : ∀ A B : Model, Flat l (error A B) → Model.same A B) : congruent μ ν := by
  have he : mmse μ 0 = mmse ν 0 := by
    have ht := ((finite_limit_zero hμ).sub (finite_limit_zero hν)).mono_left hl
    exact sub_eq_zero.mp (tendsto_nhds_unique ht (by simpa using hf 0))
  by_cases h : mmse μ 0 = 0
  · obtain ⟨a,ha⟩ := singleton_of_zero hμ h
    obtain ⟨b,hb⟩ := singleton_of_zero hν (he.symm.trans h)
    have h1 : mass μ a = 1 := by simpa using full_mass ha
    have h2 : mass ν b = 1 := by simpa using full_mass hb
    apply finite_transport ha hb (b:=b-a) (Or.inl rfl)
    simp [motion,h1,h2]
  obtain ⟨A,ha⟩ := centered_of_ne_zero hμ h
  obtain ⟨B,hb⟩ := centered_of_ne_zero hν (he ▸ h)
  exact Realizes.congruent_of_same hμ hν ha hb (step A B (flat_of_realizes ha hb hl hf))

end Low

end MMSE
