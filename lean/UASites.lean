import UAOrigin

/-! # Nearest unit sites in the central perturbation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Pattern

def unitSites : Finset ℝ := {1, -1}

def side (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

lemma side_mem (y : ℝ) : side y ∈ unitSites := by unfold side; split <;> simp [unitSites]

lemma side_sq (y : ℝ) : (y-side y)^2 = (|y|-1)^2 := by
  unfold side
  split
  · rename_i h
    rw [abs_of_nonneg h]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    ring

lemma side_lower (hS : 0 ≤ S) (y : ℝ) :
    gk S y 0 ≤ Real.exp (S/2) * gk S y (side y) := by
  rw [gk, gk, ← Real.exp_add, Real.exp_le_exp, sub_zero, side_sq]
  nlinarith [mul_nonneg hS (abs_nonneg y), congrArg (fun z => S*z) (sq_abs y)]

lemma side_weight (S y : ℝ) :
    gk S y 0 * Real.exp (S * (|y|-3/2)) = Real.exp (-S) * gk S y (side y) := by
  rw [gk, gk, ← Real.exp_add, ← Real.exp_add, sub_zero, side_sq]
  congr 1
  nlinarith only [congrArg (fun z => S*z) (sq_abs y)]

lemma side_outer (hS : 0 ≤ S) (hy : |y| ≤ 3/2) (hu : 2 ≤ |u|) :
    gk S y u ≤ Real.exp (S * (|y|-3/2)) * gk S y (side y) := by
  have h : (2-|y|)^2 ≤ (y-u)^2 := by
    rw [← sq_abs (y-u)]
    apply pow_le_pow_left₀ (by linarith)
    linarith [abs_sub_abs_le_abs_sub u y, abs_sub_comm y u]
  rw [gk, gk, ← Real.exp_add, Real.exp_le_exp, side_sq]
  nlinarith only [mul_le_mul_of_nonneg_left h hS]

variable (p : Pattern k d)

lemma unit_subset : unitSites ⊆ p.base.S := by
  intro x hx
  simp only [unitSites, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact p.pos
  · exact p.neg

lemma unit_weight (hx : x ∈ unitSites) : p.base.w x = p.base.w 1 := by
  simp only [unitSites, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · rfl
  · exact p.pair

lemma no_origin : 0 ∉ p.base.S := by
  intro h
  have := p.one_le 0 h
  norm_num at this

/-- The two ordinary sites adjacent to the origin. -/
def core : Cloud where
  S := unitSites
  w u := if u ∈ unitSites then p.base.w u else 0
  nonempty := ⟨1, by simp [unitSites]⟩
  pos u hu := by rw [if_pos hu]; exact p.base.pos _ (p.unit_subset hu)
  off u hu := if_neg hu

lemma core_weight (hu : u ∈ unitSites) : p.core.w u = p.base.w u := if_pos hu

lemma core_control (h : p.base.Controlled C) : p.core.Controlled C := by
  constructor
  · have he : p.core.total = ∑ u ∈ unitSites, p.base.w u :=
      Finset.sum_congr rfl fun _ hu => p.core_weight hu
    rw [he]
    exact (Finset.sum_le_sum_of_subset_of_nonneg p.unit_subset
      (fun u _ _ => p.base.weight_nonneg u)).trans h.total_le
  · intro u hu
    rw [p.core_weight hu]
    exact h.floor u (p.unit_subset hu)

lemma core_bound (u : ℝ) (hu : u ∈ p.core.S) : |u| ≤ d :=
  p.bound u (p.unit_subset hu)

/-- The adjacent sites with the small central mass inserted. -/
def corePlus (N : ℝ) : Cloud := p.core.addOrigin (p.tiny_pos N)

lemma corePlus_bound (N u : ℝ) (hu : u ∈ (p.corePlus N).S) : |u| ≤ d :=
  Cloud.support_addOrigin (p.tiny_pos N) (by linarith [p.radius]) p.core_bound u hu

lemma no_origin_core : 0 ∉ p.core.S := fun h => p.no_origin (p.unit_subset h)

lemma left_eq_addOrigin :
    ∀ᶠ N : ℝ in atTop, p.left N = p.base.addOrigin (p.tiny_pos N) := by
  have he {X Y : Cloud} (hS : X.S = Y.S) (hw : X.w = Y.w) : X = Y := by
    cases X
    cases Y
    simp only at hS hw
    congr
  filter_upwards [p.change] with N hN
  exact he hN.1 (funext hN.2.2.1)

end Pattern

end Inverse

end MMSE
