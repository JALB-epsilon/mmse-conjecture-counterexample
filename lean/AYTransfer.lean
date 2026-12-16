import AYEntry

/-! # Transport of the algebraic constraints through compatible arithmetic -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

namespace Certificate

variable {E F : Type} [Zero E] [One E] [Add E] [Sub E] [Mul E] [SMul ℤ E]
    [Zero F] [One F] [Add F] [Sub F] [Mul F] [SMul ℤ F]
    {r : E → F → Prop} {x : Fin 9 → E} {y : Fin 9 → F}

lemma map_square (h : Table.Compatible r) (hx : ∀ i, r (x i) (y i)) (a t : Fin 9) :
    r (squarePart (x a) (x t)) (squarePart (y a) (y t)) :=
  h.sub (h.sub (h.mul (hx t) (hx t)) (h.mul (hx a) (hx t))) (h.scale _ h.one)

lemma map_root (h : Table.Compatible r) (hx : ∀ i, r (x i) (y i)) (a b c t : Fin 9) :
    r (rootPoly (x a) (x b) (x c) (x t)) (rootPoly (y a) (y b) (y c) (y t)) :=
  h.sub (h.mul (h.sub (hx t) (hx c)) (map_square h hx a t)) (h.mul (hx b) (hx t))

lemma map_pair (h : Table.Compatible r) (hx : ∀ i, r (x i) (y i)) (a b t : Fin 9) :
    r (pairPart (x a) (x b) (x t)) (pairPart (y a) (y b) (y t)) :=
  h.add (h.mul (hx b) (h.add (h.scale _ h.one) (h.mul (hx t) (hx t))))
    (h.mul (map_square h hx a t) (map_square h hx a t))

lemma map_heavier (h : Table.Compatible r) (hx : ∀ i, r (x i) (y i)) :
    r (heavier x) (heavier y) :=
  h.sub
    (h.mul (h.mul (hx 1) (hx 1)) (h.mul (map_pair h hx 0 3 7) (map_pair h hx 0 3 8)))
    (h.mul (h.mul (hx 3) (hx 3)) (h.mul (map_pair h hx 0 1 5) (map_pair h hx 0 1 6)))

lemma map_diff (h : Table.Compatible r) (hx : ∀ i, r (x i) (y i)) (n : ℕ) :
    r (Table.difference (trunk x) n) (Table.difference (trunk y) n) :=
  h.map_difference (fun i => hx ⟨i.val,by omega⟩) n

lemma map_equations (h : Table.Compatible r) (hx : ∀ i, r (x i) (y i)) (i : Fin 9) :
    r (equations x i) (equations y i) := by
  fin_cases i
  · exact map_diff h hx 3
  · exact map_diff h hx 4
  · exact map_diff h hx 5
  · exact map_diff h hx 6
  · exact map_root h hx 0 1 2 5
  · exact map_root h hx 0 1 2 6
  · exact map_root h hx 0 3 4 7
  · exact map_root h hx 0 3 4 8
  exact h.sub (h.sub (hx 6) (hx 5)) (h.sub (hx 8) (hx 7))

lemma map_correction (h : Table.Compatible r) (hx : ∀ i, r (x i) (y i)) (i : Fin 9) :
    r (correction x i) (correction y i) := by
  have hh (j : Fin 9) := h.scale (U i j) (h.scale (factor j:ℤ) (map_equations h hx j))
  exact h.add (h.add (h.add (h.add (h.add (h.add (h.add (h.add
    (hh 0) (hh 1)) (hh 2)) (hh 3)) (hh 4)) (hh 5)) (hh 6)) (hh 7)) (hh 8)

end Certificate

end Sharp

end Three

end MMSE
