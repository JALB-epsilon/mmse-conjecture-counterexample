import UCMajorant

/-! # Uniform Mellin domination under bounded imaginary shifts -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

variable {h : ℝ} {n : ℕ}

namespace Mellin

def wave (ζ : ℂ) (u : ℝ) : ℂ := (u : ℂ)^(-Complex.I*ζ)

lemma wave_measurable (ζ : ℂ) : Measurable (wave ζ) := by
  unfold wave
  fun_prop

lemma wave_continuous (hu : 0 < u) : Continuous (fun ζ : ℂ => wave ζ u) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))

lemma wave_continuousAt (ζ : ℂ) (hu : 0 < u) : ContinuousAt (wave ζ) u :=
  Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl hu))

lemma wave_norm (ζ : ℂ) (hu : 0 < u) : ‖wave ζ u‖ = u ^ ζ.im := by
  rw [wave, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

lemma wave_small (hz : |ζ.im| ≤ n) (hu : 0 < u) (hu' : u ≤ 1) :
    ‖wave ζ u‖ ≤ (u^n)⁻¹ := by
  rw [wave_norm ζ hu, ← Real.rpow_natCast, ← Real.rpow_neg hu.le]
  exact Real.rpow_le_rpow_of_exponent_ge hu hu' (abs_le.mp hz).1

lemma wave_large (hz : |ζ.im| ≤ n) (hu : 1 ≤ u) :
    ‖wave ζ u‖ ≤ u^n := by
  rw [wave_norm ζ (zero_lt_one.trans_le hu), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hu (abs_le.mp hz).2

lemma moment_integrable (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u^n * Real.exp (-u/b)) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (le_refl (1:ℝ)) (show 0 < 1/b by positivity)
  simpa only [Real.rpow_one, Real.rpow_natCast, show ∀ u : ℝ, -(1/b)*u = -u/b from
    fun u => by ring] using hi

end Mellin

lemma Cloud.B_measurable (P : Cloud) : Measurable P.B := by
  have hi : StronglyMeasurable (Function.uncurry P.R) := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry Cloud.R Cloud.m Cloud.N Cloud.D ek
    fun_prop
  exact Measurable.mul (by unfold prefactor; fun_prop)
    (StronglyMeasurable.integral_prod_right hi).measurable

namespace Pattern
open Mellin
variable (p : Pattern k d)

lemma normalized_measurable (N : ℝ) : Measurable (p.normalized N) := by
  unfold normalized complexDiff
  have h₁ := (p.left N).B_measurable
  have h₂ := (p.right N).B_measurable
  fun_prop

lemma gap_measurable (h N : ℝ) : Measurable (p.scaledGap h N) := by
  unfold scaledGap
  have h₁ := p.normalized_measurable N
  have h₂ := p.normalized_measurable (h*N)
  fun_prop

lemma weighted_domination (hh : 1 ≤ h) (hk : 2*(n+1)+1 ≤ k) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ n → ∀ u : ℝ, 0 < u →
        ‖Mellin.wave ζ u * p.scaledGap h N u‖ ≤ b u := by
  obtain ⟨C, hc, he⟩ := p.gap_bounds hh hk
  let b₀ := fun u : ℝ => p.lowCost C h * Real.exp 1 * (u^0 * Real.exp (-u/512))
  let b₁ := fun u : ℝ => p.upperCost C h * (u^n * Real.exp (-u/512))
  have hi₀ : IntegrableOn b₀ (Ioi 0) :=
    (moment_integrable 0 (by norm_num : (0:ℝ) < 512)).const_mul _
  have hi₁ : IntegrableOn b₁ (Ioi 0) :=
    (moment_integrable n (by norm_num : (0:ℝ) < 512)).const_mul _
  refine ⟨b₀+b₁, hi₀.add hi₁, ?_⟩
  have h₀ := p.lowCost_nonneg hc h
  have h₁ := p.upperCost_nonneg hc h
  filter_upwards [he] with N hN
  intro ζ hz u hu
  rw [norm_mul, Pi.add_apply]
  unfold b₀ b₁
  rcases le_total u 1 with hu'|hu'
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ (u^n)⁻¹ * (p.lowCost C h * u^n) :=
        mul_le_mul (wave_small hz hu hu') ((hN u hu).1 hu') (norm_nonneg _) (by positivity)
      _ = p.lowCost C h := by field_simp
      _ ≤ _ := by
        rw [pow_zero, one_mul, mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right h₀ (Real.one_le_exp_iff.mpr (by linarith))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul (wave_large hz hu') ((hN u hu).2 hu')
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Pattern

end Inverse

end MMSE
