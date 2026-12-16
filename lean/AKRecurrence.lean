import AKCore

/-! # Triangular recurrences of the finite table -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


namespace Table

variable {E : Type} [Zero E] [One E] [Add E] [Sub E] [Mul E] [SMul ℤ E]
  {k l a n : ℕ} {p : Triple E}

omit [One E] [Sub E] [Mul E] [SMul ℤ E] in
lemma total_congr {f g : ℕ → E} (h : ∀ i < n, f i = g i) : total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => h i (by omega)),h n (by omega)]

omit [Sub E] in
lemma product_congr {T U : ℕ → ℕ → E}
    (h : ∀ i ≤ k, ∀ j ≤ l, a+i+j ≠ 0 → T (k-i) (l-j) = U (k-i) (l-j)) :
    product p T a k l = product p U a k l := by
  apply total_congr
  intro i hi
  apply total_congr
  intro j hj
  split
  · rfl
  · next hn => rw [h i (by omega) j (by omega) hn]

omit [Sub E] in
lemma moments_apply (p : Triple E) (hn : n ≤ 18) :
    moments p n = (jac p n).1 := fill_apply (Nat.lt_succ_of_le hn)

lemma ratios_apply (p : Triple E) (hl : 2*k+l ≤ 16) :
    ratios p k l = moments p (2*k+l+1) - product p (ratios p) 0 k l := by
  have hk : k < 9 := by omega
  have hj : l < 17-2*k := by omega
  rw [ratios,fill_apply hk,row,fill_apply hj]
  congr 1
  apply product_congr
  intro i hi j hj' hn
  by_cases h : i = 0
  · subst i
    rw [Nat.sub_zero,if_pos rfl,fill_apply (show l-j < l by omega),fill_apply hk,row,
      fill_apply (show l-j < 17-2*k by omega)]
  rw [if_neg (show k-i ≠ k by omega), fill_apply (show k-i < k by omega),
    fill_apply (show k-i < 9 by omega)]

lemma ratios_unique {T : ℕ → ℕ → E}
    (h : ∀ k l, 2*k+l ≤ 16 →
      T k l = moments p (2*k+l+1) - product p T 0 k l) (hl : 2*k+l ≤ 16) :
    ratios p k l = T k l := by
  suffices ∀ n k l, k+l < n → 2*k+l ≤ 16 → ratios p k l = T k l by
    exact this (k+l+1) k l (by omega) hl
  intro n
  induction n with
  | zero => intro k l hn; omega
  | succ n ih =>
    intro k l hn hm
    rw [ratios_apply p hm,h k l hm]
    congr 1
    exact product_congr fun i hi j hj hh => ih _ _ (by omega) (by omega)

lemma total_eq_sum {G : Type} [AddCommMonoid G] (f : ℕ → G) (n : ℕ) :
    total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Finset.sum_range_succ,ih]

end Table


end Three

end MMSE
