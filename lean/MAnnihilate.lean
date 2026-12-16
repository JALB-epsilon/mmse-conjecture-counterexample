import MSix

/-! # A positive test with double zeros at the known squared ratios -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b c d δ s t r x y z h T C : ℝ} {m n k i j : ℕ} {f g : ℝ → ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : Finset ℝ}
namespace Mixture
variable {P : Mixture ι} {Q : Mixture κ}

def residualWeight (P : Mixture ι) (L : Finset ℝ) (j : ℕ) (i : ι) :=
  P.w i * (P.r i ^ 2)^j * ∏ t ∈ L, (P.r i ^ 2 - t)^2

def tested (P : Mixture ι) (L : Finset ℝ) (j : ℕ) := ∑' i, P.residualWeight L j i

lemma residualWeight_nn (P : Mixture ι) (L : Finset ℝ) (j : ℕ) (i : ι) :
    0 ≤ P.residualWeight L j i :=
  mul_nonneg (mul_nonneg (P.w_pos i).le (by positivity)) (Finset.prod_nonneg fun _ _ => sq_nonneg _)

lemma residualWeight_step (ht : t ∉ L) (P : Mixture ι) (j : ℕ) (i : ι) :
    P.residualWeight (insert t L) j i = P.residualWeight L (j+2) i -
        2*t*P.residualWeight L (j+1) i + t^2*P.residualWeight L j i := by
  unfold residualWeight
  rw [Finset.prod_insert ht,pow_add,pow_succ (P.r i ^2) j]
  ring

lemma test_sum (hp : P.Strip) (L : Finset ℝ) (j : ℕ) :
    Summable (P.residualWeight L j) := by
  induction L using Finset.induction_on generalizing j with
  | empty =>
    refine (P.moments_sum hp (2*j)).congr fun i => ?_
    simp [residualWeight,pow_mul]
  | @insert t L ht ih =>
    refine (((ih (j+2)).sub ((ih (j+1)).mul_left (2*t))).add
      ((ih j).mul_left (t^2))).congr fun i => ?_
    exact (residualWeight_step ht P j i).symm

lemma tested_step (hp : P.Strip) (ht : t ∉ L) (j : ℕ) :
    P.tested (insert t L) j =
      P.tested L (j+2) - 2*t*P.tested L (j+1) + t^2*P.tested L j := by
  have h1 := test_sum hp L (j+2)
  have h2 := (test_sum hp L (j+1)).mul_left (2*t)
  have h3 := (test_sum hp L j).mul_left (t^2)
  unfold tested
  rw [←tsum_mul_left,←tsum_mul_left,←h1.tsum_sub h2,←(h1.sub h2).tsum_add h3]
  exact tsum_congr (residualWeight_step ht P j)

lemma tested_empty (P : Mixture ι) (j : ℕ) : P.tested ∅ j = P.evenMoment j := by
  simp [tested,residualWeight,evenMoment,logMoment,pow_mul]

lemma tested_zero (P : Mixture ι) (h : ∀ i, P.r i^2 ∈ L) (j : ℕ) : P.tested L j = 0 := by
  have hz : ∀ i, P.residualWeight L j i = 0 := fun i =>
    mul_eq_zero_of_right _ (Finset.prod_eq_zero (h i) (by simp))
  simp [tested,hz]

lemma zero_support (hp : P.Strip) (h : P.tested L 0 = 0) (i : ι) : P.r i^2 ∈ L := by
  by_contra hn
  have h0 := (test_sum hp L 0).le_tsum i (fun k _ => P.residualWeight_nn L 0 k)
  change _ ≤ P.tested L 0 at h0
  rw [h] at h0
  have hh : 0 < P.residualWeight L 0 i := by
    rw [residualWeight,pow_zero,mul_one]
    exact mul_pos (P.w_pos i) (Finset.prod_pos (fun t ht => sq_pos_of_ne_zero
      (sub_ne_zero.mpr (by rintro rfl; exact hn ht))))
  exact hh.not_ge h0

lemma tested_diff (hp : P.Strip) (hq : Q.Strip)
    (he : ∀ i < 2*L.card+j, P.evenMoment i = Q.evenMoment i) :
    P.tested L j - Q.tested L j = P.evenMoment (2*L.card+j) - Q.evenMoment (2*L.card+j) := by
  induction L using Finset.induction_on generalizing j with
  | empty => simp [tested_empty]
  | @insert t L ht ih =>
    rw [Finset.card_insert_of_notMem ht] at he ⊢
    have h1 := ih (j:=j) fun i hi => he i (by omega)
    have h2 := ih (j:=j+1) fun i hi => he i (by omega)
    rw [he _ (by omega),sub_self] at h1 h2
    rw [tested_step hp ht,tested_step hq ht,sub_eq_zero.mp h1,sub_eq_zero.mp h2,
      show 2*(L.card+1)+j = 2*L.card+(j+2) by omega]
    rw [←ih (j:=j+2) (fun i hi => he i (by omega))]
    ring

theorem first_bound (hp : P.Strip) (hq : Q.Strip) (h : ∀ i, P.r i^2 ∈ L)
    (he : firstDiff P.evenMoment Q.evenMoment j) :
    j < 2*L.card ∨ (j = 2*L.card ∧ P.evenMoment j < Q.evenMoment j) := by
  rcases lt_or_ge j (2*L.card) with hlt|hge
  · exact Or.inl hlt
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hge
  have ht := tested_diff (L:=L) (j:=k) hp hq he.1
  rw [tested_zero P h] at ht
  rcases k.eq_zero_or_pos with hk|hk
  · subst k
    have hq0 : 0 ≤ Q.tested L 0 := tsum_nonneg (Q.residualWeight_nn L 0)
    exact Or.inr ⟨by omega,lt_of_le_of_ne (by linarith only [ht,hq0]) he.2⟩
  have hz := tested_diff (L:=L) (j:=0) hp hq (fun i hi => he.1 i (by omega))
  rw [tested_zero P h,he.1 _ (by omega),sub_self] at hz
  have hz' : Q.tested L 0 = 0 := by linarith only [hz]
  rw [tested_zero Q (zero_support hq hz')] at ht
  exact (he.2 (sub_eq_zero.mp (ht.symm.trans (sub_self 0)))).elim

end Mixture

end MMSE
