import UGProfile
import UGAggregate

/-! # Spatial scales and mass reserves for one approximation step -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}

open Real

def radius (L : ℝ) := Real.exp (3*L/50)
def distance (L : ℝ) := Real.exp (L/4)
def allowance (L : ℝ) := Real.exp (-9*L/10)
def reserve (L : ℝ) := Real.exp (-L/5)

def slot : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1

def site (L : ℝ) (j : Option (Fin n)) := 3 * (slot j : ℝ) * distance L

lemma slot_le (j : Option (Fin n)) : slot j ≤ n := by
  cases j with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

lemma slot_inj : Function.Injective (slot (n := n)) := by
  rintro (_|i) (_|j) <;> simp [slot]
  exact Fin.ext

lemma slot_gap {i j : Option (Fin n)} (hij : i ≠ j) : 1 ≤ |(slot i:ℝ) - slot j| := by
  rcases lt_or_gt_of_ne (slot_inj.ne hij) with h|h
  · have hp : (slot i : ℝ) + 1 ≤ slot j := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith : 1 ≤ -((slot i:ℝ)-slot j)) (neg_le_abs _)
  have hp : (slot j : ℝ) + 1 ≤ slot i := by exact_mod_cast Nat.succ_le_of_lt h
  exact le_trans (by linarith : 1 ≤ (slot i:ℝ)-slot j) (le_abs_self _)

lemma sites_apart (L : ℝ) {i j : Option (Fin n)} (hij : i ≠ j) :
    3 * distance L ≤ |site L i - site L j| := by
  have hd : 0 < distance L := Real.exp_pos _
  rw [show site L i - site L j = 3 * distance L * ((slot i : ℝ)-slot j)
    by unfold site; ring, abs_mul, abs_of_pos (by positivity : 0 < 3*distance L)]
  exact le_mul_of_one_le_right (by positivity) (slot_gap hij)

lemma small_radius (hL : 1000 ≤ L) : radius L ≤ distance L :=
  Real.exp_le_exp.mpr (by linarith)

lemma local_radius (hd : d ≤ Real.exp (L/100)) (hy : |y| ≤ L/10) :
    dilation y * d ≤ radius L := by
  refine (mul_le_mul_of_nonneg_left hd (dilation_pos y).le).trans ?_
  rw [dilation,radius,← Real.exp_add,Real.exp_le_exp]
  linarith [(abs_le.mp hy).1]

lemma local_spacing (hL : 1000 ≤ L) (hy : |y| ≤ L/10) :
    Real.exp (-L/3) ≤ dilation y :=
  Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).2])

lemma site_bound (hL : 1000 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100)) (j : Option (Fin n)) :
    |site L j| + radius L ≤ Real.exp (L/3) := by
  have hp : (slot j:ℝ) ≤ Real.exp (L/100) := (Nat.cast_le.mpr (slot_le j)).trans hn
  have hd : 0 < distance L := Real.exp_pos _
  have h₁ : |site L j| ≤ 3*Real.exp (L/100+L/4) := by
    rw [site,abs_of_nonneg (by positivity : 0 ≤ 3*(slot j:ℝ)*distance L),Real.exp_add,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by gcongr) hd.le
  have h₂ : radius L ≤ Real.exp (L/100+L/4) := Real.exp_le_exp.mpr (by linarith)
  have h₃ : 4 ≤ Real.exp (L/3-(L/100+L/4)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  calc
    _ ≤ 4 * Real.exp (L/100+L/4) := by linarith
    _ ≤ Real.exp (L/3-(L/100+L/4)) * Real.exp (L/100+L/4) :=
      mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,sub_add_cancel]

lemma groups_separate (hL : 1000 ≤ L) {H : Option (Fin n) → Cloud}
    (h : ∀ i, ∀ x ∈ (H i).S, |x-site L i| ≤ radius L) :
    Separate H (distance L) := by
  intro i j hij x hx y hy
  have h₁ := h i x hx
  have h₂ := h j y hy
  have ub := abs_sub_le (site L i) x (site L j)
  rw [abs_sub_comm (site L i) x] at ub
  linarith [sites_apart L hij,abs_sub_le x y (site L j),small_radius hL]

lemma groups_bound (hL : 1000 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100))
    {H : Option (Fin n) → Cloud}
    (h : ∀ i, ∀ x ∈ (H i).S, |x-site L i| ≤ radius L) (i : Option (Fin n))
    (x : ℝ) (hx : x ∈ (H i).S) : |x| ≤ Real.exp (L/3) := by
  have hh := abs_add_le (x-site L i) (site L i)
  rw [sub_add_cancel] at hh
  linarith only [hh,h i x hx,site_bound hL hn i]

lemma allowance_small (hL : 1000 ≤ L) : allowance L ≤ 1/8 := by
  rw [allowance,neg_mul,neg_div,Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((by linarith : 8 ≤ 9*L/10+1).trans (Real.add_one_le_exp _))

lemma allowance_reserve (hL : 1000 ≤ L) :
    allowance L * Real.exp (L/3)^2 + reserve (1000*L) ≤ reserve L := by
  have he : allowance L * Real.exp (L/3)^2 = Real.exp (-7*L/30) := by
    rw [allowance,sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he,reserve,reserve]
  have hp : Real.exp (-(1000*L)/5) ≤ Real.exp (-7*L/30) :=
    Real.exp_le_exp.mpr (by linarith)
  have hq : 2 ≤ Real.exp (L/30) :=
    (by linarith : 2 ≤ L/30+1).trans (Real.add_one_le_exp _)
  calc
    _ ≤ Real.exp (L/30)*Real.exp (-7*L/30) := by
      linarith only [hp,mul_le_mul_of_nonneg_right hq (Real.exp_pos (-7*L/30)).le]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma mass_reserve (hL : 1000 ≤ L) :
    allowance L + reserve (1000*L) ≤ reserve L := by
  have he : 1 ≤ Real.exp (L/3)^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (by linarith))
  have hu : 0 ≤ allowance L := (Real.exp_pos _).le
  linarith only [le_mul_of_one_le_right hu he,allowance_reserve hL]

end Placement

end Inverse

end MMSE
