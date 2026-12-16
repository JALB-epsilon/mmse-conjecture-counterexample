import MGrid

/-! # Convexity and supporting lines for the unnormalized risk -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

lemma grid_convex_y (hd : 0 < d) (s y : ℝ) (k : ℕ) :
    blockRisk (grid 0 d (k+1)) units s y+blockRisk (grid d d (k+1)) units s y <
    blockRisk (grid 0 d (k+2)) units s y+blockRisk (grid d d k) units s y := by
  let z := d+k*d
  have h1 : grid 0 d (k+1) = insert 0 (grid d d k) := by rw [grid_head,zero_add]
  have h2 : grid d d (k+1) = insert z (grid d d k) := grid_tail d d k
  have h3 : grid 0 d (k+2) = insert 0 (insert z (grid d d k)) := by
    rw [grid_head,zero_add,h2]
  rw [h1,h2,h3]
  exact energy_endpoints (scores_pos (units_pos _) s y) (by exact mul_pos one_pos (K_pos _ _ _))
    (by exact mul_pos one_pos (K_pos _ _ _)) (by unfold z;positivity)
    (fun _ hx => hd.trans_le (grid_bounds hd hx).1) (fun _ hx => (grid_bounds hd hx).2)

lemma grid_convex (hd : 0 < d) (s : ℝ) (k : ℕ) :
    total s d (k+1)+total s d (k+1) < total s d (k+2)+total s d k := by
  have hi (a : ℝ) (n : ℕ) := block_int (units_pos (grid a d n)) s
  have hl := (hi 0 (k+1)).add (hi d (k+1))
  have hr := (hi 0 (k+2)).add (hi d k)
  have ht : (∫ y, blockRisk (grid 0 d (k+1)) units s y+blockRisk (grid d d (k+1)) units s y) <
      ∫ y, blockRisk (grid 0 d (k+2)) units s y+blockRisk (grid d d k) units s y := by
    by_contra! he
    obtain ⟨y,h⟩ := tight_integral hl hr (fun y => (grid_convex_y hd s y k).le) he
    exact (grid_convex_y hd s y k).not_ge h
  rw [integral_add (hi _ _) (hi _ _),integral_add (hi _ _) (hi _ _)] at ht
  change blockMM (grid 0 d (k+1)) units s + blockMM (grid d d (k+1)) units s <
    blockMM (grid 0 d (k+2)) units s + blockMM (grid d d k) units s at ht
  simpa only [total_at] using ht

def slopeAt (s d : ℝ) (k : ℕ) := total s d (k+1)-total s d k
def intercept (s d : ℝ) (m : ℕ) := total s d m-slopeAt s d m*m

lemma slope_mono (hd : 0 < d) (s : ℝ) : Monotone (slopeAt s d) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold slopeAt
  linarith [grid_convex hd s k]

lemma supporting (hd : 0 < d) (s : ℝ) (m k : ℕ) :
    slopeAt s d m*k+intercept s d m ≤ total s d k := by
  have hh := slope_mono hd s
  unfold intercept
  rcases le_total m k with h|h
  · induction k, h using Nat.le_induction with
    | base => linarith
    | succ k h ih =>
      have hx : slopeAt s d m ≤ total s d (k+1)-total s d k := hh h
      rw [Nat.cast_succ]
      linarith
  induction h using Nat.decreasingInduction with
  | self => linarith
  | of_succ k h ih =>
    have hx : total s d (k+1)-total s d k ≤ slopeAt s d m := hh (by omega)
    rw [Nat.cast_succ] at ih
    linarith


end MMSE
