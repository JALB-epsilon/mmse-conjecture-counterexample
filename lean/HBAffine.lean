import HBFlux

/-! # Affine exponents after removing a nearest Gaussian likelihood -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Horizon

namespace GapReduction

variable {S : Finset ℝ} {w : ℝ → ℝ} {p q c ε x z t l r L s : ℝ}

def offset (c p i : ℝ) := phi i c - phi p c
def rise (ε p i : ℝ) := ε * (p-i)
def rel (w : ℝ → ℝ) (p i : ℝ) := w i / w p

def level (c p x z : ℝ) := phi x c + phi z c - phi p c
def drift (c ε p x z : ℝ) := ε * (c + p - x - z)

def ratio (w : ℝ → ℝ) (c ε p s y i : ℝ) :=
  rel w p i * Real.exp (-s * (offset c p i + rise ε p i * y))

lemma phi_diff (c ε p i y : ℝ) :
    phi i (c + ε*y) - phi p (c + ε*y) = offset c p i + rise ε p i * y := by
  unfold offset rise phi
  ring

lemma phi_sum (hε : ε^2 = 1) (c p x z y : ℝ) :
    phi x (c+ε*y) + phi z (c+ε*y) =
      phi p (c+ε*y) + (level c p x z + drift c ε p x z * y + y^2/2) := by
  unfold level drift phi
  linear_combination y^2 / 2 * hε

lemma amp_factored (hp : 0 < w p) (c ε s y i : ℝ) :
    amp w s (c+ε*y) i = amp w s (c+ε*y) p * ratio w c ε p s y i := by
  rw [amp, amp, ratio, rel, ← phi_diff]
  rw [show -s * (phi i (c+ε*y) - phi p (c+ε*y)) =
    -s * phi i (c+ε*y) - -s * phi p (c+ε*y) by ring, Real.exp_sub]
  field_simp

lemma ratio_self (hp : 0 < w p) (c ε s y : ℝ) :
    ratio w c ε p s y p = 1 := by
  simp [ratio,rel,offset,rise,div_self hp.ne']

lemma flux_factored (hp : 0 < w p) (hε : ε^2 = 1) (S : Finset ℝ) (c x z s y : ℝ) :
    flux S w x z s (c+ε*y) = (w p)⁻¹ *
      (Real.exp (-s * (level c p x z + drift c ε p x z * y + y^2/2)) /
        ∑ i ∈ S, ratio w c ε p s y i) := by
  have he : (∑ i ∈ S, amp w s (c+ε*y) i) =
      amp w s (c+ε*y) p * ∑ i ∈ S, ratio w c ε p s y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => amp_factored hp c ε s y i)
  rw [flux,he,phi_sum hε,mul_add (-s),Real.exp_add,amp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

lemma common_lower (S : Finset ℝ) (v : ℝ → ℝ) (h : ∀ i ∈ S, 0 < v i) :
    ∃ δ > 0, ∀ i ∈ S, δ ≤ v i := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image v hn
  exact ⟨v i,h i hi,hmin⟩

lemma interpolated_lower {a b δ y : ℝ} (h₀ : δ ≤ b) (hL : δ ≤ b + a*L)
    (hy : y ∈ Icc 0 L) : δ ≤ b + a*y := by
  rcases le_total 0 a with ha|ha
  · exact h₀.trans (le_add_of_nonneg_right (mul_nonneg ha hy.1))
  exact hL.trans (by linarith [mul_le_mul_of_nonpos_left hy.2 ha])

lemma phi_nonneg (i t : ℝ) : 0 ≤ phi i t := by unfold phi; positivity

lemma phi_pos {i t : ℝ} (hne : i ≠ t) : 0 < phi i t :=
  half_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))

lemma half_offset (hp : p = c + ε*L) (hq : q = c - ε*L) (i : ℝ) :
    offset c p i = (i-p)*(i-q)/2 := by
  rw [offset,phi,phi,hp,hq]
  ring

lemma half_rise (hε : ε^2 = 1) (hp : p = c + ε*L) (hq : q = c - ε*L) :
    rise ε p q = 2*L := by
  rw [rise,hp,hq]
  linear_combination 2*L*hε

lemma at_endpoint (hp : p = c + ε*L) (i : ℝ) :
    offset c p i + rise ε p i * L = phi i p := by
  rw [← phi_diff,← hp]
  simp [phi]

lemma half_lower (hp : p = c + ε*L) (hq : q = c - ε*L)
    (haway : ∀ i ∈ S, i ≠ p → i ≠ q → 0 < (i-p)*(i-q)) :
    ∃ δ > 0, ∀ i ∈ (S.erase p).erase q, ∀ y ∈ Icc 0 L,
      δ ≤ offset c p i + rise ε p i * y := by
  have hpos (i : ℝ) (hi : i ∈ (S.erase p).erase q) :
      0 < min (offset c p i) (phi i p) := by
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi₃,hi₄⟩ := Finset.mem_erase.mp hi₂
    rw [half_offset hp hq]
    exact lt_min (half_pos (haway i hi₄ hi₃ hi₁)) (phi_pos hi₃)
  obtain ⟨δ,hδ,hm⟩ := common_lower _ _ hpos
  refine ⟨δ,hδ,fun i hi y hy => ?_⟩
  apply interpolated_lower (le_min_iff.mp (hm i hi)).1 _ hy
  rw [at_endpoint hp]
  exact (le_min_iff.mp (hm i hi)).2

lemma half_nearest (hp : p = c + ε*L) (hq : q = c - ε*L)
    (haway : ∀ i ∈ S, i ≠ p → i ≠ q → 0 < (i-p)*(i-q))
    (hx : x ∈ S) {y : ℝ} (hy : y ∈ Icc 0 L) :
    phi p (c+ε*y) ≤ phi x (c+ε*y) := by
  rw [← sub_nonneg,phi_diff]
  refine interpolated_lower ?_ ?_ hy
  · rw [half_offset hp hq]
    by_cases h : x = p
    · simp [h]
    by_cases k : x = q
    · simp [k]
    exact (half_pos (haway x hx h k)).le
  rw [at_endpoint hp]
  exact phi_nonneg _ _

lemma half_phase (hε : ε^2 = 1) (hp : p = c + ε*L) (hq : q = c - ε*L)
    (haway : ∀ i ∈ S, i ≠ p → i ≠ q → 0 < (i-p)*(i-q)) (hx : x ∈ S) (z : ℝ)
    (y : ℝ) (hy : y ∈ Icc 0 L) :
    0 ≤ level c p x z + drift c ε p x z * y + y^2/2 := by
  have h := add_le_add (half_nearest hp hq haway hx hy) (phi_nonneg z (c+ε*y))
  rw [add_zero,phi_sum hε c p x z y] at h
  linarith only [h]

end GapReduction

end Horizon

end MMSE
