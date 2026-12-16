import UYPair

/-! # Reconstruction across the frequency band -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Spectral

open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
variable {G : ℂ → ℂ} {χ : Fin n → ℂ → ℂ}

lemma partition_error (hL : 1000000 ≤ L) (hg : Target L G)
    (hb : ∀ ω : ℝ, ‖∑ i, χ i ω‖ ≤ 1)
    (hc : ∀ ω : ℝ, |ω| ≤ 30000*L^2 → ‖1 - ∑ i, χ i ω‖ ≤ Real.exp (-3000*L))
    (ω : ℝ) :
    cost ω * ‖G ω - ∑ i, χ i ω * G ω‖ ≤ Real.exp (-2400*L) := by
  rw [← Finset.sum_mul,← one_sub_mul,weighted_product]
  rcases le_total |ω| (30000*L^2) with h|h
  · refine (mul_le_mul (hc ω h) (hg.real ω) (mul_nonneg (cost_pos _).le (norm_nonneg _))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · have ht : ‖1 - ∑ i, χ i ω‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith [hb ω]
    exact (mul_le_mul ht (hg.far ω h) (mul_nonneg (cost_pos _).le (norm_nonneg _))
      (by norm_num)).trans (exp_factor (by linarith))


theorem partition_approx (h : Band p H L) (hg : Target L G)
    (hn : (n:ℝ) ≤ Real.exp (L/1000))
    (hb : ∀ ω : ℝ, ‖∑ i, χ i ω‖ ≤ 1)
    (hc : ∀ ω : ℝ, |ω| ≤ 30000*L^2 → ‖1 - ∑ i, χ i ω‖ ≤ Real.exp (-3000*L))
    (hu : ∀ i, Fits p H L (fun ω => χ i ω * G ω)
      (Real.exp (L/500)) (Real.exp (-(94/100)*L)) (Real.exp (-2500*L))) :
    Fits p H L (fun ω => G ω)
      (Real.exp (L/100)) (Real.exp (-(93/100)*L)) (Real.exp (-2200*L)) := by
  have ht := (Fits.sum (F:=fun i ω => χ i ω * G ω) hu).adjust
    (partition_error h.large hg hb hc)
  refine ht.mono le_rfl ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]
  · refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]
  · have he : (n:ℝ) * Real.exp (-2500*L) ≤ Real.exp (-2400*L) := by
      refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [h.pos]
    exact (le_trans (by linarith : Real.exp (-2400*L) + n*Real.exp (-2500*L) ≤
      2 * Real.exp (-2400*L)) (exp_factor (by linarith [h.large])))


theorem assemble {g : ℝ → ℝ} (h : Band p H L) (hg : Target L G)
    (hspec : ∀ ω : ℝ, G ω = spec g ω) (hH : H' ≤ H)
    (hinv : ∀ j : ℝ, |j| ≤ 61000*L^2 →
      ∃ N₁ N₂ : ℝ, ∃ a₁ a₂ : ℂ → ℂ,
      p.LocalInverse H L j N₁ a₁ ∧ p.LocalInverse H L j N₂ a₂ ∧
      ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
        a₁ z * p.score N₁ z + a₂ z * p.score N₂ z = 1)
    (hw : ∃ n : ℕ, ∃ j : Fin n → ℝ, ∃ χ : Fin n → ℂ → ℂ,
      (n:ℝ) ≤ Real.exp (L/1000) ∧ (∀ i, Window L (j i) (χ i)) ∧
      (∀ ω : ℝ, ‖∑ i, χ i ω‖ ≤ 1) ∧
      ∀ ω : ℝ, |ω| ≤ 30000*L^2 → ‖1 - ∑ i, χ i ω‖ ≤ Real.exp (-3000*L)) :
    ComplexBatch p H' L g := by
  obtain ⟨n,j,χ,hn,hχ,hb,hc⟩ := hw
  have hu (i : Fin n) : Fits p H L (fun ω => χ i ω * G ω)
      (Real.exp (L/500)) (Real.exp (-(94/100)*L)) (Real.exp (-2500*L)) := by
    obtain ⟨N,M,a,b,ha,hb',he⟩ := hinv _ (hχ i).center
    exact window_approx h hg (hχ i) ha hb' he
  have ht := (partition_approx h hg hn hb hc hu).mono hH le_rfl le_rfl le_rfl
  rw [show (fun ω : ℝ => G ω) = spec g from funext hspec] at ht
  exact ht

end Spectral

end Inverse

end MMSE
