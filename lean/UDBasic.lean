import UDSetup
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Elementary identities for complex profiles and finite groups -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {P Q : Cloud} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → Cloud}

lemma ek_norm (s : ℂ) (y u : ℝ) : ‖ek s y u‖ = gk s.re y u := by
  rw [ek, gk, Complex.norm_exp, ← Complex.ofReal_sub, ← Complex.ofReal_pow]
  simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

lemma ek_real (S y u : ℝ) : ek S y u = (gk S y u : ℂ) := by
  simp [ek, gk]

lemma gk_pos (S y u : ℝ) : 0 < gk S y u := Real.exp_pos _

lemma prefactor_norm (s : ℂ) : ‖prefactor s‖ = ‖s‖ * √‖s‖ / √(2*π) := by
  rw [prefactor, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real, Real.sqrt_eq_rpow ‖s‖]

lemma prefactor_real (ht : 0 < t) :
    prefactor (t : ℂ) = ((t * √t / √(2*π) : ℝ) : ℂ) := by
  rw [prefactor, Complex.ofReal_div, Complex.ofReal_mul, Real.sqrt_eq_rpow t,
    Complex.ofReal_cpow ht.le]
  norm_num

namespace Sector

lemma A_pos (hs : Sector A s) : 0 < A := by linarith [hs.large]

lemma norm_pos (hs : Sector A s) : 0 < ‖s‖ :=
  hs.pos.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))

lemma ne_zero (hs : Sector A s) : s ≠ 0 := norm_pos_iff.mp hs.norm_pos

lemma norm_le (hs : Sector A s) : ‖s‖ ≤ 2*s.re := by
  have hl := Real.log_pos (show 1 < A by linarith [hs.large])
  have h : π / (A + 10 * Real.log A) ≤ 1 :=
    (div_le_iff₀ (by linarith [hs.large])).mpr (by linarith [hs.large, Real.pi_lt_four])
  refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
  rw [abs_of_pos hs.pos, two_mul]
  exact add_le_add_right (hs.angle.trans (mul_le_of_le_one_left hs.pos.le h)) _

lemma sqrt_norm_le (hs : Sector A s) : √‖s‖ ≤ 2 * √s.re := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [hs.norm_le, hs.pos, Real.sq_sqrt hs.pos.le]⟩

lemma ofReal (hA : 16 ≤ A) (ht : 0 < t) : Sector A (t : ℂ) := by
  refine ⟨hA, ht, ?_⟩
  have hl := Real.log_pos (show 1 < A by linarith)
  simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
  have hp : 0 < A := by linarith
  positivity

end Sector

namespace Cloud

lemma weight_nonneg (P : Cloud) (u : ℝ) : 0 ≤ P.w u := by
  by_cases h : u ∈ P.S
  · exact (P.pos u h).le
  · exact (P.off u h).ge

lemma mem_of_weight_ne (hu : P.w u ≠ 0) : u ∈ P.S := by
  by_contra h
  exact hu (P.off u h)

lemma total_pos (P : Cloud) : 0 < P.total := Finset.sum_pos P.pos P.nonempty

lemma Dpos_pos (P : Cloud) (S y : ℝ) : 0 < P.Dpos S y :=
  Finset.sum_pos (fun u hu => mul_pos (P.pos u hu) (gk_pos _ _ _)) P.nonempty

lemma D_real (P : Cloud) (S y : ℝ) : P.D S y = (P.Dpos S y : ℂ) := by
  simp [D, Dpos, ek_real]

lemma D_le (P : Cloud) (s : ℂ) (y : ℝ) : ‖P.D s y‖ ≤ P.Dpos s.re y := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [norm_mul, ek_norm, Complex.norm_real, Real.norm_of_nonneg (P.pos u hu).le]

lemma exists_nearest (P : Cloud) (y : ℝ) : ∃ u, P.Nearest y u :=
  P.S.exists_min_image (fun u => |y-u|) P.nonempty

namespace Groups

lemma weight_le (hg : P.Groups I H) {i : ι} (hi : i ∈ I) (u : ℝ) :
    (H i).w u ≤ P.w u := by
  rw [hg u]
  exact Finset.single_le_sum (fun j _ => (H j).weight_nonneg u) hi

lemma mem (hg : P.Groups I H) {i : ι} (hi : i ∈ I) (hu : u ∈ (H i).S) : u ∈ P.S :=
  mem_of_weight_ne (((H i).pos u hu).trans_le (hg.weight_le hi u)).ne'

lemma cover (hg : P.Groups I H) (hu : u ∈ P.S) : ∃ i ∈ I, u ∈ (H i).S := by
  have h := (P.pos u hu).ne'
  rw [hg u] at h
  obtain ⟨i, hi, hiu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, hi, mem_of_weight_ne hiu⟩

lemma sum (hg : P.Groups I H) (f : ℝ → ℂ) :
    (∑ u ∈ P.S, (P.w u : ℂ) * f u) =
      ∑ i ∈ I, ∑ u ∈ (H i).S, ((H i).w u : ℂ) * f u := by
  unfold Groups at hg
  simp_rw [hg, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => (Finset.sum_subset
    (fun _ hu => Groups.mem hg hi hu) ?_).symm
  intro u _ hu
  simp [(H i).off u hu]

lemma sum_real (hg : P.Groups I H) (f : ℝ → ℝ) :
    (∑ u ∈ P.S, P.w u * f u) = ∑ i ∈ I, ∑ u ∈ (H i).S, (H i).w u * f u := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hg.sum (fun u => (f u : ℂ))

lemma total (hg : P.Groups I H) : P.total = ∑ i ∈ I, (H i).total := by
  simpa [Cloud.total] using hg.sum_real (fun _ => 1)

end Groups

end Cloud

end Inverse

end MMSE
