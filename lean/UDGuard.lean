import UDBasic

/-! # Complex posterior identities under a denominator bound -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {P Q : Cloud} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → Cloud}

lemma gk_integrable (hS : 0 < S) (u : ℝ) : Integrable (fun y => gk S y u) := by
  have h := (integrable_exp_neg_mul_sq (half_pos hS)).comp_sub_right u
  convert h using 1
  funext y
  unfold gk
  congr 1
  ring

lemma gk_integral (hS : 0 < S) (u : ℝ) : (∫ y : ℝ, gk S y u) = √(2*π) / √S := by
  have h : (fun y => gk S y u) = (fun y => Real.exp (-(S/2)*(y-u)^2)) := by
    funext y
    unfold gk
    congr 1
    ring
  rw [h, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(S/2)*y^2)),
    integral_gaussian, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

namespace Cloud

/-- A quantitative nonvanishing hypothesis, also useful outside the uniform sector. -/
def Guarded (P : Cloud) (L : ℝ) (s : ℂ) : Prop :=
  ∀ y : ℝ, P.Dpos s.re y ≤ L * ‖P.D s y‖

lemma guarded_real (P : Cloud) (t : ℝ) : P.Guarded 1 (t : ℂ) := by
  intro y
  rw [D_real, Complex.norm_real, Real.norm_of_nonneg (P.Dpos_pos _ _).le, one_mul,
    Complex.ofReal_re]

lemma Dpos_integrable (P : Cloud) (hS : 0 < S) : Integrable (P.Dpos S) :=
  integrable_finset_sum _ fun u _ => (gk_integrable hS u).const_mul (P.w u)

lemma Dpos_integral (P : Cloud) (hS : 0 < S) :
    (∫ y : ℝ, P.Dpos S y) = P.total * (√(2*π) / √S) := by
  unfold Dpos
  rw [integral_finset_sum _ (fun u _ => (gk_integrable hS u).const_mul _)]
  simp_rw [integral_const_mul, gk_integral hS, total, Finset.sum_mul]

lemma Dpos_anti (P : Cloud) (hst : S ≤ t) (y : ℝ) : P.Dpos t y ≤ P.Dpos S y := by
  refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (P.pos u hu).le
  apply Real.exp_le_exp.mpr
  gcongr

namespace Guarded

variable {L : ℝ}

lemma mono (hg : P.Guarded L s) (hle : L ≤ A) : P.Guarded A s :=
  fun y => (hg y).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

lemma D_ne (hg : P.Guarded L s) (y : ℝ) : P.D s y ≠ 0 := by
  intro h
  have hD := hg y
  rw [h, norm_zero, mul_zero] at hD
  exact (P.Dpos_pos s.re y).not_ge hD

lemma centered (hg : P.Guarded L s) (y : ℝ) :
    (∑ u ∈ P.S, (P.w u : ℂ) * ek s y u * ((u : ℂ) - P.m s y)) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change P.N s y - P.D s y * (P.N s y / P.D s y) = 0
  rw [mul_div_cancel₀ _ (hg.D_ne y), sub_self]

lemma cross (hg : P.Guarded L s) (y : ℝ) (z : ℂ) :
    P.R s y = ∑ u ∈ P.S, (P.w u : ℂ) *
      (ek s y u * ((u : ℂ) - P.m s y) * ((u : ℂ) - z)) := by
  calc
    _ = P.R s y + (∑ u ∈ P.S, (P.w u : ℂ) * ek s y u *
        ((u : ℂ) - P.m s y)) * (P.m s y - z) := by rw [hg.centered y, zero_mul, add_zero]
    _ = _ := by
      rw [R, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring

lemma m_support (hg : P.Guarded L s) (hd : 0 ≤ d)
    (hm : ∀ u ∈ P.S, |u| ≤ d) (y : ℝ) : ‖P.m s y‖ ≤ L * d := by
  rw [m, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hg.D_ne y)),
    mul_right_comm L d]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hg y) hd)
  rw [N, Dpos, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro u hu
  rw [norm_mul, norm_mul, ek_norm, Complex.norm_real, Real.norm_of_nonneg (P.pos u hu).le,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hm u hu) (mul_nonneg (P.pos u hu).le (gk_pos _ _ _).le)

lemma R_support (hg : P.Guarded L s) (hd : 0 ≤ d)
    (hm : ∀ u ∈ P.S, |u| ≤ d) (y : ℝ) :
    ‖P.R s y‖ ≤ P.Dpos s.re y * (d + L*d)^2 := by
  rw [R, Dpos, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro u hu
  rw [norm_mul, norm_mul, ek_norm, Complex.norm_real, Real.norm_of_nonneg (P.pos u hu).le,
    norm_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    (mul_nonneg (P.pos u hu).le (gk_pos _ _ _).le)
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hg.m_support hd hm y))
  simpa using hm u hu

lemma R_continuous (hg : P.Guarded L s) : Continuous (P.R s) := by
  have h : Continuous (P.m s) :=
    Continuous.div (f := P.N s) (g := P.D s)
      (by unfold N ek; fun_prop) (by unfold D ek; fun_prop) hg.D_ne
  unfold R ek
  fun_prop

lemma R_integrable (hg : P.Guarded L s) (hp : 0 < s.re) : Integrable (P.R s) := by
  obtain ⟨u, _, hu⟩ := P.S.exists_max_image (fun u => |u|) P.nonempty
  exact ((P.Dpos_integrable hp).mul_const _).mono' hg.R_continuous.aestronglyMeasurable
    (ae_of_all _ (hg.R_support (abs_nonneg u) hu))

end Guarded

end Cloud

end Inverse

end MMSE
