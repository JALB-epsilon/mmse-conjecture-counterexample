import MBlockRisk

/-! # Translation and reflection of finite configurations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

def motion (b c x : ℝ) := b+c*x

lemma motion_injective (b : ℝ) (hc : c = 1 ∨ c = -1) : Function.Injective (motion b c) := by
  intro x y he
  unfold motion at he
  rcases hc with rfl|rfl <;> linarith

lemma motion_surjective (b : ℝ) (hc : c = 1 ∨ c = -1) : Function.Surjective (motion b c) := by
  intro y
  refine ⟨c*(y-b),?_⟩
  rcases hc with rfl|rfl <;> unfold motion <;> ring

lemma motion_sq (hc : c = 1 ∨ c = -1) (b x y : ℝ) :
    (motion b c x-motion b c y)^2 = (x-y)^2 := by
  rcases hc with rfl|rfl <;> unfold motion <;> ring

lemma energy_motion (hw : ∀ x ∈ S, 0 < w x) (hc : c = 1 ∨ c = -1)
    (he : ∀ x ∈ S, v (motion b c x) = w x) :
    energy (S.image (motion b c)) v = energy S w := by
  let T := S.image (motion b c)
  have hv : ∀ x ∈ T, 0 < v x := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [he z hz]
    exact hw z hz
  have hu (u) : atPoint T v (motion b c u) = atPoint S w u := by
    rw [atPoint,Finset.sum_image (motion_injective b hc).injOn]
    apply Finset.sum_congr rfl
    intro x hx
    rw [motion_sq hc,he _ hx]
  obtain ⟨z,hz⟩ := motion_surjective b hc (center T v)
  refine le_antisymm ((energy_min hv _).trans_eq (hu (center S w))) ?_
  exact (energy_min hw z).trans_eq ((hu z).symm.trans (congrArg (atPoint T v) hz))

lemma block_motion (hw : ∀ x ∈ S, 0 < w x) (hc : c = 1 ∨ c = -1)
    (he : ∀ x ∈ S, v (motion b c x) = w x) (s : ℝ) :
    blockMM (S.image (motion b c)) v s = blockMM S w s := by
  let g := blockRisk (S.image (motion b c)) v s
  have ha (y) : g (√s*b+c*y) = blockRisk S w s y := by
    apply energy_motion (scores_pos hw _ y) hc
    intro x hx
    rw [scores,he _ hx,scores,K_eq,K_eq]
    have he' : (√s*b+c*y-√s*motion b c x)^2 = (y-√s*x)^2 := by
      rcases hc with rfl|rfl <;> unfold motion <;> ring
    rw [he']
  have hb : (∫ y, g (√s*b+c*y)) = ∫ y, g y := by
    rcases hc with rfl|rfl
    · simp only [one_mul,integral_add_left_eq_self]
    simp only [neg_one_mul]
    exact (integral_neg_eq_self (fun u => g (√s*b+u)) volume).trans
      (integral_add_left_eq_self _ _)
  exact hb.symm.trans (integral_congr_ae (ae_of_all _ ha))


end MMSE
