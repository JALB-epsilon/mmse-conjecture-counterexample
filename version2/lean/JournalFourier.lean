import UPUniform
import UWPrepared
import UBScore
import UBTilt
import UTInverse

/-! # Lemmas 4.1(ii), 5.1 and 6.1 without auxiliary assumptions -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Journal
open Complex (I)
open Inverse

private lemma decay_width {A D : ℝ} (hA : 16 ≤ A) (hd : A+10*Real.log A+4 ≤ D) :
    π / D ≤ width A := by
  unfold width
  have hl := Real.log_nonneg (by linarith : 1 ≤ A)
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hd

/-- Lemma 4.1(ii). The Fourier integral of the difference of the two profiles converges absolutely
in the closed strip, is holomorphic near it and satisfies the bound (4.3). -/
theorem residual_transform :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : Cloud, Prepared 1000000 L P Q → ∀ ζ : ℂ, |ζ.im| ≤ 100000 →
      Integrable (fun x : ℝ => Complex.exp (-I*ζ*x) * ((P.profile x - Q.profile x : ℝ) : ℂ)) ∧
      AnalyticAt ℂ (fun ζ : ℂ =>
        ∫ x : ℝ, Complex.exp (-I*ζ*x) * ((P.profile x - Q.profile x : ℝ) : ℂ)) ζ ∧
      ‖∫ x : ℝ, Complex.exp (-I*ζ*x) * ((P.profile x - Q.profile x : ℝ) : ℂ)‖ ≤
        Real.exp (100*L - π*|ζ.re|/(6*L)) := by
  have ht : Tendsto (fun L : ℝ => 5*L) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [Prepared.envelope, eventually_ge_atTop (1:ℝ),
    ht.eventually (width_eventually (1/5) (by norm_num))] with L env hL hw P Q h ζ hz
  have H := env P Q h
  have he (ζ : ℂ) (x : ℝ) : Complex.exp (-I*ζ*x) * ((P.profile x - Q.profile x : ℝ) : ℂ) =
      Complex.exp (-I*ζ*x) * Prepared.residual P Q (Complex.exp x) := by
    simp only [Prepared.residual, Cloud.B_exp, Complex.ofReal_sub]
  simp only [he]
  have hb : 2*Real.exp (99*L) ≤ Real.exp (100*L) := by
    have h₂ : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    rw [show 100*L = L + 99*L by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _)
  refine ⟨H.integrable (by linarith), H.holomorphic (by linarith),
    (H.decay (by linarith)).trans ?_⟩
  rw [sub_eq_add_neg, Real.exp_add]
  apply mul_le_mul hb _ (Real.exp_pos _).le (Real.exp_pos _).le
  have hw' : π / (6*L) ≤ width (5*L) := decay_width H.large (by linarith)
  rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hw' (abs_nonneg _)

/-- Lemma 5.1, uniformly on the frequency rectangle. -/
theorem reduction {m : ℕ} {d K : ℝ} (p : Pattern m d) (hk : 2*(K+2) < (m:ℝ)) :
    ∃ C : ℝ, ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.re - N^2/π| ≤ K → |ζ.im| ≤ K →
      ‖p.score N ζ - p.modelFactor N * Mellin.tail N ζ (Mellin.logistic N)‖ ≤
        C * N^5 * Real.exp (-9*N/4) := by
  obtain ⟨C, hC, h⟩ := p.regularAt_eventually
  exact ⟨p.movingCost C K, (h.and (Mellin.tilt_eventually hC K)).mono
    fun N hN ζ hr hi => hN.1.moving_error hk (hN.2 ζ hr hi)⟩

/-- Lemma 6.1. -/
theorem inversion {d : ℝ} (p : Pattern 1000000 d) (H : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℝ, |j| ≤ 61000*L^2 →
      ∃ N₁ N₂ : ℝ, ∃ a₁ a₂ : ℂ → ℂ, p.LocalInverse H L j N₁ a₁ ∧ p.LocalInverse H L j N₂ a₂ ∧
        ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
          a₁ z * p.score N₁ z + a₂ z * p.score N₂ z = 1 :=
  p.local_inverse (by norm_num) p.analytic_score H

#print axioms residual_transform
#print axioms reduction
#print axioms inversion
end MMSE.Journal
