import UZSetup
import UGProfile
import UPRegular

/-! # Matching the prescribed total mass of every perturbation packet -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Assembly

open Complex (I)

variable {m n : ℕ} {d H L N x y r ω : ℝ} {p : Pattern m d} {f : ℝ → ℝ}

open Placement

def mass (p : Pattern m d) (N : ℝ) := 1 + tiny p.base N

lemma one_mass (p : Pattern m d) (N : ℝ) : 1 ≤ mass p N :=
  le_add_of_nonneg_right (p.tiny_pos N).le

lemma mass_pos (p : Pattern m d) (N : ℝ) : 0 < mass p N :=
  one_pos.trans_le (one_mass p N)

def normalized (p : Pattern m d) (N : ℝ) (P : Cloud) :=
  copyCloud P 0 one_pos (inv_pos.mpr (mass_pos p N))

def first (p : Pattern m d) (N : ℝ) := normalized p N (p.left N)
def second (p : Pattern m d) (N : ℝ) := normalized p N (p.right N)

def coefficient (p : Pattern m d) (N : ℝ) (w : ℂ) := -w.re * mass p N

lemma normalized_profile (p : Pattern m d) (N : ℝ) (P : Cloud) (x : ℝ) :
    (normalized p N P).profile x = (mass p N)⁻¹ * P.profile x := by
  rw [normalized,Cloud.profile,copy_value _ _ _ _ (Real.exp_pos _),Cloud.profile]
  ring_nf

lemma coefficient_profile (p : Pattern m d) (N x : ℝ) (w : ℂ) :
    coefficient p N w * ((first p N).profile x - (second p N).profile x) =
      -w.re * p.diff N x := by
  rw [coefficient,first,second,normalized_profile,normalized_profile,Pattern.diff,
    ← mul_sub,← mul_assoc,mul_assoc (-w.re),mul_inv_cancel₀ (mass_pos p N).ne',mul_one]

lemma coefficient_floor (p : Pattern m d) (N : ℝ) (w : ℂ) :
    |w.re| ≤ |coefficient p N w| := by
  rw [coefficient,abs_mul,abs_neg,abs_of_pos (mass_pos p N)]
  exact le_mul_of_one_le_right (abs_nonneg _) (one_mass p N)

lemma coefficient_bound (h : mass p N ≤ 2) (w : ℂ) :
    |coefficient p N w| ≤ 2*‖w‖ := by
  rw [coefficient,abs_mul,abs_neg,abs_of_pos (mass_pos p N),mul_comm]
  exact mul_le_mul h (Complex.abs_re_le_norm w) (abs_nonneg _) (by norm_num)

variable {P : Cloud} {C : ℝ}

lemma unit_mass (h : P.total = mass p N) : (normalized p N P).total = 1 := by
  rw [normalized,copy_total,h,inv_mul_cancel₀ (mass_pos p N).ne']

lemma normalized_floor (hL : 1 ≤ L) (hc : C ≤ 999*L) (h : P.Controlled C)
    (hm : P.total = mass p N) : (normalized p N P).Controlled (1000*L) := by
  refine ⟨by rw [unit_mass hm]; norm_num,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  rw [normalized,copy_weight,le_inv_mul_iff₀ (mass_pos p N)]
  have h₁ : mass p N ≤ Real.exp L := by
    rw [← hm]
    linarith only [h.total_le,hL,Real.add_one_le_exp L]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans (le_trans ?_ (h.floor _ hu))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hc]

lemma packet_family (p : Pattern m d) :
    ∀ᶠ N : ℝ in atTop, mass p N ≤ 2 ∧
      ∀ L : ℝ, 1 ≤ L → N ≤ 500*L → Packet m d L (first p N) (second p N) := by
  obtain ⟨C,hC,_,hr⟩ := p.regular
  filter_upwards [hr,p.change,eventually_ge_atTop (2*C)] with N h he hn
  obtain ⟨hl,hr,hsl,hsr,_⟩ := h
  obtain ⟨_,_,_,_,hml,hmr,hmatch⟩ := he
  change (p.left N).total = mass p N at hml
  change (p.right N).total = mass p N at hmr
  refine ⟨hml ▸ hl.total_le,fun L hL hN => ?_⟩
  refine ⟨unit_mass hml,unit_mass hmr,
    normalized_floor hL (by linarith only [hL,hN,hn]) hl hml,
    normalized_floor hL (by linarith only [hL,hN,hn]) hr hmr,
    copy_spaced hsl 0 one_pos (inv_pos.mpr (mass_pos p N)),
    copy_spaced hsr 0 one_pos (inv_pos.mpr (mass_pos p N)),?_⟩
  simpa only [one_mul] using copy_matched hmatch 0 one_pos (inv_pos.mpr (mass_pos p N))

end Assembly

end Inverse

end MMSE
