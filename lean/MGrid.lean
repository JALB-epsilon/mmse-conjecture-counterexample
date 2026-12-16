import MBlockMotion

/-! # Finite arithmetic progressions and their edges -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

def grid (a d : ℝ) (k : ℕ) := (Finset.range k).image (fun i : ℕ => a+i*d)

lemma grid_mem : x ∈ grid a d k ↔ ∃ i : ℕ, i < k ∧ x = a+i*d := by
  simp [grid,eq_comm]

lemma grid_get (a d : ℝ) (hi : i < k) : a+i*d ∈ grid a d k := grid_mem.mpr ⟨i,hi,rfl⟩

lemma grid_first (a d : ℝ) (hk : 0 < k) : a ∈ grid a d k := by
  simpa using grid_get a d hk

lemma grid_inj (a : ℝ) (hd : 0 < d) : Function.Injective (fun i : ℕ => a+i*d) := by
  intro i j he
  exact_mod_cast mul_right_cancel₀ hd.ne' (add_left_cancel he)

lemma grid_card (a : ℝ) (hd : 0 < d) (k : ℕ) : (grid a d k).card = k := by
  rw [grid,Finset.card_image_of_injective _ (grid_inj a hd),Finset.card_range]

lemma grid_bounds (hd : 0 < d) (hx : x ∈ grid a d k) : a ≤ x ∧ x < a+k*d := by
  obtain ⟨i,hi,rfl⟩ := grid_mem.mp hx
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hi) hd) _⟩

lemma grid_dif (hd : 0 < d) (hx : x ∈ grid a d k) (hy : y ∈ grid a d k) (h : x < y) :
    d ≤ y-x ∧ (y-x < 2*d → y-x = d) := by
  obtain ⟨i,hi,rfl⟩ := grid_mem.mp hx
  obtain ⟨j,hj,rfl⟩ := grid_mem.mp hy
  have hij : i < j := by
    exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_add_lt_add_left h) hd.le)
  have h1 : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  refine ⟨by nlinarith,fun he => ?_⟩
  have h2 : j = i+1 := by
    by_contra hn
    have : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
    nlinarith
  rw [h2]
  push_cast
  ring

lemma grid_tail (a d : ℝ) (k : ℕ) :
    grid a d (k+1) = insert (a+k*d) (grid a d k) := by
  rw [grid,Finset.range_add_one,Finset.image_insert]
  rfl

lemma grid_head (a d : ℝ) (k : ℕ) :
    grid a d (k+1) = insert a (grid (a+d) d k) := by
  ext x
  rw [Finset.mem_insert,grid_mem,grid_mem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => left;simp
    | succ i => exact Or.inr ⟨i,by omega,by push_cast;ring⟩
  rintro (rfl|⟨i,hi,rfl⟩)
  · exact ⟨0,by omega,by simp⟩
  exact ⟨i+1,by omega,by push_cast;ring⟩

lemma grid_shift (a d b : ℝ) (k : ℕ) :
    (grid a d k).image (motion b 1) = grid (b+a) d k := by
  rw [grid,Finset.image_image,grid]
  exact Finset.image_congr fun i _ => by simp [Function.comp_apply,motion,add_assoc]

def units : ℝ → ℝ := fun _ => 1
lemma units_pos (S : Finset ℝ) : ∀ x ∈ S, 0 < units x := fun _ _ => zero_lt_one

def total (s d : ℝ) (k : ℕ) := blockMM (grid 0 d k) units s

lemma total_at (a d s : ℝ) (k : ℕ) : blockMM (grid a d k) units s = total s d k := by
  have ht := block_motion (units_pos (grid 0 d k)) (b:=a) (c:=1) (v:=units)
    (Or.inl rfl) (fun _ _ => rfl) s
  simpa only [grid_shift,add_zero,total] using ht


end MMSE
