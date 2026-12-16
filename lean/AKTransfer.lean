import AKCore

/-! # Transfer of the arithmetic calculation to any compatible interpretation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


namespace Table

variable {R S : Type} [Zero R] [One R] [Add R] [Sub R] [Mul R] [SMul ℤ R]
  [Zero S] [One S] [Add S] [Sub S] [Mul S] [SMul ℤ S]

structure Compatible (r : R → S → Prop) : Prop where
  zero : r 0 0
  one : r 1 1
  add : ∀ {u v x y}, r u x → r v y → r (u+v) (x+y)
  sub : ∀ {u v x y}, r u x → r v y → r (u-v) (x-y)
  mul : ∀ {u v x y}, r u x → r v y → r (u*v) (x*y)
  scale : ∀ (a : ℤ) {u x}, r u x → r (a • u) (a • x)

lemma map_fill {A B : Type} {r : A → B → Prop} {x : A} {y : B}
    {f : (ℕ → A) → ℕ → A} {g : (ℕ → B) → ℕ → B} (z : r x y)
    (h : ∀ (u : ℕ → A) (v : ℕ → B), (∀ i, r (u i) (v i)) → ∀ j, r (f u j) (g v j))
    (n i : ℕ) : r (fill x f n i) (fill y g n i) := by
  induction n generalizing i with
  | zero => exact z
  | succ n ih =>
    simp only [fill]
    split
    · exact h _ _ ih _
    exact ih _

namespace Compatible

variable {r : R → S → Prop} {p : Triple R} {q : Triple S}

def triple (r : R → S → Prop) (p : Triple R) (q : Triple S) :=
  r p.a q.a ∧ r p.b q.b ∧ r p.c q.c

lemma map_jac (h : Compatible r) (hp : triple r p q) (n : ℕ) :
    r (jac p n).1 (jac q n).1 ∧ r (jac p n).2.1 (jac q n).2.1 ∧
      r (jac p n).2.2 (jac q n).2.2 := by
  induction n with
  | zero => exact ⟨h.one,h.zero,h.zero⟩
  | succ n ih =>
    exact ⟨ih.2.1,h.add (h.add (h.scale _ ih.1) (h.mul hp.1 ih.2.1))
      (h.mul hp.2.1 ih.2.2),h.add ih.2.1 (h.mul hp.2.2 ih.2.2)⟩

lemma map_moments (h : Compatible r) (hp : triple r p q) (n : ℕ) :
    r (moments p n) (moments q n) :=
  map_fill h.zero (fun _ _ _ i => (h.map_jac hp i).1) _ n

lemma map_total (h : Compatible r) {f : ℕ → R} {g : ℕ → S}
    (hf : ∀ i, r (f i) (g i)) (n : ℕ) : r (total f n) (total g n) := by
  induction n with
  | zero => exact h.zero
  | succ n ih => exact h.add ih (hf n)

lemma map_product (h : Compatible r) (hp : triple r p q) {T : ℕ → ℕ → R} {U : ℕ → ℕ → S}
    (ht : ∀ i j, r (T i j) (U i j)) (a k l : ℕ) :
    r (product p T a k l) (product q U a k l) := by
  apply h.map_total
  intro i
  apply h.map_total
  intro j
  split
  · exact h.zero
  exact h.scale _ (h.mul (h.map_moments hp _) (ht _ _))

lemma map_row (h : Compatible r) (hp : triple r p q) {T : ℕ → ℕ → R} {U : ℕ → ℕ → S}
    (ht : ∀ i j, r (T i j) (U i j)) (k l : ℕ) : r (row p T k l) (row q U k l) := by
  apply map_fill h.zero
  intro x y hxy j
  apply h.sub (h.map_moments hp _)
  apply h.map_product hp
  intro i n
  split
  · exact hxy _
  exact ht _ _

lemma map_ratios (h : Compatible r) (hp : triple r p q) (k l : ℕ) :
    r (ratios p k l) (ratios q k l) := by
  have hh : ∀ l, r (ratios p k l) (ratios q k l) :=
    map_fill (r:=fun (x : ℕ → R) (y : ℕ → S) => ∀ i, r (x i) (y i)) (fun _ => h.zero)
      (fun _ _ hs j i => h.map_row hp hs j i) 9 k
  exact hh l

lemma map_loss (h : Compatible r) (hp : triple r p q) (k l : ℕ) :
    r (loss p k l) (loss q k l) :=
  h.sub (h.map_moments hp _) (h.map_product hp (h.map_ratios hp) _ _ _)

lemma map_integrated (h : Compatible r) (hp : triple r p q) (n : ℕ) :
    r (integrated p n) (integrated q n) :=
  h.map_total (fun _ => h.scale _ (h.map_loss hp _ _)) _

lemma map_difference (h : Compatible r) {x : Fin 5 → R} {y : Fin 5 → S}
    (hx : ∀ i, r (x i) (y i)) (n : ℕ) : r (difference x n) (difference y n) :=
  h.sub (h.map_integrated (p:=left x) (q:=left y) ⟨hx 0,hx 1,hx 2⟩ n)
    (h.map_integrated (p:=right x) (q:=right y) ⟨hx 0,hx 3,hx 4⟩ n)

end Compatible
end Table


end Three

end MMSE
