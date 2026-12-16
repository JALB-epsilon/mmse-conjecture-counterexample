import HXWave

/-! # Finite approximations with exponentially small remainders -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Horizon

variable {a b c d h B C D H L T s t r x y : ℝ} {m n k j : ℕ} {f g u v : ℝ → ℝ}
  {S : Finset ℝ} {A : ℝ → ℝ → ℝ}

def term (A : ℝ → ℝ → ℝ) (s H : ℝ) := Real.exp (-s*H) * A H s

/-- B controls both the coefficient sum and the approximation error separately. -/
def Approx (T B : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (S : Finset ℝ) (A : ℝ → ℝ → ℝ),
    (∀ H ∈ S, 0 ≤ H ∧ Wave (A H)) ∧
    (∀ s ≥ 1, ∑ H ∈ S, |A H s| ≤ B) ∧
    (∀ s ≥ 1, |f s - ∑ H ∈ S, term A s H| ≤ B * Real.exp (-s*T))

def Expand (f : ℝ → ℝ) : Prop :=
  ∃ δ > 0, ∃ C ≥ 1, ∀ m : ℕ, Approx (m * δ) (C^(m+1)) f

lemma Approx.mono (hf : Approx T B f) (ht : H ≤ T) (hb : B ≤ C) : Approx H C f := by
  obtain ⟨S,A,hw,hs,he⟩ := hf
  have hB : 0 ≤ B := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans (hs 1 le_rfl)
  refine ⟨S,A,hw,fun s h => (hs s h).trans hb,fun s h => (he s h).trans ?_⟩
  exact mul_le_mul hb (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith)))
    (by positivity) (hB.trans hb)

lemma Approx.congr (hf : Approx T B f) (he : ∀ s ≥ 1, f s = g s) : Approx T B g := by
  obtain ⟨S,A,hw,hs,hh⟩ := hf
  exact ⟨S,A,hw,hs,fun s h => (he s h) ▸ hh s h⟩

lemma Approx.error (hB : 0 ≤ B) (he : ∀ s ≥ 1, |f s| ≤ B * Real.exp (-s*T)) :
    Approx T B f := by
  exact ⟨∅,0,by simp,by simp [hB],by simpa using he⟩

lemma Approx.zero (T : ℝ) : Approx T 0 (fun _ => 0) := error le_rfl (by simp)

lemma Wave.term (hf : Wave f) (hH : 0 ≤ H) (hb : ∀ s ≥ 1, |f s| ≤ B) (T : ℝ) :
    Approx T B (fun s => Real.exp (-s*H) * f s) := by
  have hB := (abs_nonneg _).trans (hb 1 le_rfl)
  refine ⟨{H},fun _ => f,by simp [hH,hf],by simpa using hb,fun s _ => ?_⟩
  simp only [Finset.sum_singleton,Horizon.term,sub_self,abs_zero]
  positivity

lemma Approx.scale (hf : Approx T B f) (a : ℝ) :
    Approx T (|a| * B) (fun s => a * f s) := by
  obtain ⟨S,A,hw,hs,he⟩ := hf
  refine ⟨S,fun H s => a*A H s,fun H h => ⟨(hw H h).1,(hw H h).2.scale a⟩,?_,?_⟩
  · intro s h
    simp only [abs_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs s h) (abs_nonneg _)
  intro s h
  have eq (H : ℝ) : term (fun H s => a*A H s) s H = a*term A s H := by
    simp only [term];ring
  simp only [eq,← Finset.mul_sum,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he s h) (abs_nonneg _)

lemma Approx.extend (hf : Approx T B f) :
    ∃ (S : Finset ℝ) (A : ℝ → ℝ → ℝ), (∀ H ∈ S, 0 ≤ H) ∧ (∀ H, Wave (A H)) ∧
    (∀ (P : Finset ℝ), S ⊆ P → (∀ s ≥ 1, ∑ H ∈ P, |A H s| ≤ B) ∧
      (∀ s ≥ 1, |f s - ∑ H ∈ P, term A s H| ≤ B * Real.exp (-s*T))) := by
  obtain ⟨S,A,hw,hs,he⟩ := hf
  let U := fun H => if H ∈ S then A H else fun _ : ℝ => (0:ℝ)
  refine ⟨S,U,fun H h => (hw H h).1,fun H => ?_,fun P hp => ⟨fun s h => ?_,fun s h => ?_⟩⟩
  · dsimp only [U]
    split
    · exact (hw H ‹_›).2
    exact Wave.const _
  · rw [← Finset.sum_subset hp (f:=fun H => |U H s|) (fun H _ hH => by simp [U,hH])]
    exact (Finset.sum_congr rfl (fun H hH => by simp [U,hH])).trans_le (hs s h)
  rw [← Finset.sum_subset hp (f:=term U s) (fun H _ hH => by simp [term,U,hH])]
  rw [Finset.sum_congr rfl (show ∀ H ∈ S, term U s H = term A s H from
    fun H hH => by simp [term,U,hH])]
  exact he s h

lemma Approx.add (hf : Approx T B f) (hg : Approx T C g) :
    Approx T (B+C) (fun s => f s+g s) := by
  obtain ⟨S,A,hS,ha,h⟩ := hf.extend
  obtain ⟨P,U,hP,hu,k⟩ := hg.extend
  obtain ⟨hs,he⟩ := h (S∪P) Finset.subset_union_left
  obtain ⟨hp,hg⟩ := k (S∪P) Finset.subset_union_right
  refine ⟨S∪P,fun H s => A H s+U H s,fun H hH =>
    ⟨(Finset.mem_union.mp hH).elim (hS _) (hP _),(ha H).add (hu H)⟩,?_,?_⟩
  · intro s h
    refine (Finset.sum_le_sum fun H _ => abs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hs s h) (hp s h)
  intro s h
  have hsum (H : ℝ) : term (fun H s => A H s + U H s) s H = term A s H + term U s H := by
    simp only [term,mul_add]
  simp only [hsum,Finset.sum_add_distrib,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (he s h) (hg s h))

lemma Approx.sub (hf : Approx T B f) (hg : Approx T C g) :
    Approx T (B+C) (fun s => f s-g s) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Approx.sum {ι : Type*} {I : Finset ι} {F : ι → ℝ → ℝ} {cost : ι → ℝ}
    (h : ∀ i ∈ I, Approx T (cost i) (F i)) :
    Approx T (∑ i ∈ I, cost i) (fun s => ∑ i ∈ I, F i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Approx.zero T
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma Expand.congr (hf : Expand f) (he : ∀ s ≥ 1, f s = g s) : Expand g := by
  obtain ⟨d,hd,C,hC,h⟩ := hf
  exact ⟨d,hd,C,hC,fun m => (h m).congr he⟩

lemma Expand.zero : Expand (fun _ => (0:ℝ)) :=
  ⟨1,one_pos,1,le_rfl,fun m => (Approx.zero _).mono le_rfl (by positivity)⟩

lemma Expand.add (hf : Expand f) (hg : Expand g) : Expand (fun s => f s+g s) := by
  obtain ⟨d,hd,B,hb,h⟩ := hf
  obtain ⟨a,ha,C,hc,k⟩ := hg
  refine ⟨min d a,lt_min hd ha,B+C,by linarith,fun m => ?_⟩
  have h1 := (h m).mono (mul_le_mul_of_nonneg_left (min_le_left d a) (Nat.cast_nonneg m)) le_rfl
  have h2 := (k m).mono (mul_le_mul_of_nonneg_left (min_le_right d a) (Nat.cast_nonneg m)) le_rfl
  apply (h1.add h2).mono le_rfl
  have hB : 0 ≤ B := by linarith
  have hC : 0 ≤ C := by linarith
  rw [pow_succ,pow_succ C,pow_succ (B+C),mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hB (le_add_of_nonneg_right hC) _) hB)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC (le_add_of_nonneg_left hB) _) hC)

lemma Expand.scale (hf : Expand f) (a : ℝ) : Expand (fun s => a*f s) := by
  obtain ⟨d,hd,B,hb,h⟩ := hf
  have ha := le_max_left (1:ℝ) |a|
  refine ⟨d,hd,max 1 |a| * B,one_le_mul_of_one_le_of_one_le ha hb,fun m => ?_⟩
  apply ((h m).scale a).mono le_rfl
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
    (le_self_pow₀ ha (Nat.succ_ne_zero _))) (pow_nonneg (by linarith) _)

lemma Expand.sub (hf : Expand f) (hg : Expand g) : Expand (fun s => f s-g s) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Expand.sum {ι : Type*} {I : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ I, Expand (F i)) : Expand (fun s => ∑ i ∈ I, F i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Expand.zero
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Horizon

end MMSE
