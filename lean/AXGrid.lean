import ASeven

/-! # Discrete rectangular crossing by telescoping signed edge increments -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

namespace Grid

def ConstantCell (F : ℕ → ℕ → ℝ) (i j : ℕ) :=
  F (i+1) j = F i j ∧ F i (j+1) = F i j ∧ F (i+1) (j+1) = F i j

def horizontal (F G : ℕ → ℕ → ℝ) (i j : ℕ) := G i j * (F (i+1) j - F i j)
def vertical (F G : ℕ → ℕ → ℝ) (i j : ℕ) := G i j * (F i (j+1) - F i j)

lemma cell {F G : ℕ → ℕ → ℝ} {i j : ℕ} (h : ConstantCell F i j ∨ ConstantCell G i j) :
    horizontal F G i (j+1) - horizontal F G i j =
      vertical F G (i+1) j - vertical F G i j := by
  unfold horizontal vertical
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,_⟩
  · rw [h₃,h₂,h₁]
    ring
  rw [h₂,h₁]
  ring

lemma obstruction {N : ℕ} (F G : ℕ → ℕ → ℝ)
    (hl : ∀ i ≤ N, F 0 i = 0) (hr : ∀ i ≤ N, F N i = 1)
    (hb : ∀ i ≤ N, G i 0 = 0) (ht : ∀ i ≤ N, G i N = 1)
    (hc : ∀ i < N, ∀ j < N, ConstantCell F i j ∨ ConstantCell G i j) : False := by
  let row (j : ℕ) := ∑ i ∈ Finset.range N, horizontal F G i j
  have he (j : ℕ) (hj : j < N) : row (j+1) - row j = 0 := by
    unfold row
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ Finset.range N, (vertical F G (i+1) j - vertical F G i j) :=
        Finset.sum_congr rfl fun i hi => cell (hc i (Finset.mem_range.mp hi) j hj)
      _ = vertical F G N j - vertical F G 0 j :=
        Finset.sum_range_sub (fun i => vertical F G i j) N
      _ = 0 := by
        rw [vertical,vertical,hr _ hj,hr _ hj.le,hl _ hj,hl _ hj.le]
        ring
  have h : row N - row 0 = 0 := (Finset.sum_range_sub row N).symm.trans
    (Finset.sum_eq_zero (fun j hj => he j (Finset.mem_range.mp hj)))
  have hb' : row 0 = 0 := Finset.sum_eq_zero fun i hi => by
    rw [horizontal,hb i (Finset.mem_range.mp hi).le,zero_mul]
  have ht' : row N = 1 := by
    calc
      _ = ∑ i ∈ Finset.range N, (F (i+1) N - F i N) :=
        Finset.sum_congr rfl fun i hi => by
          rw [horizontal,ht i (Finset.mem_range.mp hi).le,one_mul]
      _ = F N N - F 0 N := Finset.sum_range_sub (fun i => F i N) N
      _ = 1 := by rw [hr _ le_rfl,hl _ le_rfl,sub_zero]
  rw [ht',hb',sub_zero] at h
  exact one_ne_zero h

def atNode (a b : ℝ) (N i : ℕ) := a + (b-a)*i/N

variable {a b δ : ℝ} {N i : ℕ}

lemma start (a b : ℝ) (N : ℕ) : atNode a b N 0 = a := by simp [atNode]

lemma finish (a b : ℝ) (hn : 0 < (N:ℝ)) : atNode a b N N = b := by
  rw [atNode,mul_div_cancel_right₀ _ hn.ne',add_sub_cancel]

lemma within (hab : a ≤ b) (hn : 0 < (N:ℝ)) (hi : i ≤ N) :
    atNode a b N i ∈ Icc a b := by
  have h := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ N by exact_mod_cast hi) (sub_nonneg.mpr hab)
  rw [atNode]
  refine ⟨le_add_of_nonneg_right (by have := sub_nonneg.mpr hab; positivity),?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ hn]
  exact h

lemma step (hab : a ≤ b) (hn : 0 < (N:ℝ)) (hd : 0 < δ) (h : (b-a)/δ < N) (i : ℕ) :
    dist (atNode a b N i) (atNode a b N (i+1)) < δ := by
  have he : atNode a b N (i+1) - atNode a b N i = (b-a)/N := by
    simp only [atNode,Nat.cast_add,Nat.cast_one]
    ring
  rw [dist_comm,Real.dist_eq,he,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hn.le),
    div_lt_iff₀ hn,mul_comm]
  exact (div_lt_iff₀ hd).mp h

end Grid

end Sharp

end Three

end MMSE
