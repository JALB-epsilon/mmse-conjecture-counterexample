import SSSamples

/-! # Integer operations for the three-site Taylor coefficients -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


/-- Parameters are ordered as a, b, c, d, e. The two Jacobi matrices share a. -/
abbrev Point := Fin 5 → ℝ

structure Triple (R : Type) where
  a : R
  b : R
  c : R

def left {R : Type} (x : Fin 5 → R) : Triple R := ⟨x 0,x 1,x 2⟩

def right {R : Type} (x : Fin 5 → R) : Triple R := ⟨x 0,x 3,x 4⟩

/-- Common denominator of the expansion point for the contraction argument. -/
def D : ℕ := 10^80

lemma D_pos : 0 < D := by unfold D; positivity

def scaleAt (i : Fin 5) : ℕ := if i = 1 ∨ i = 3 then D^2 else D

def scale (x : Point) (i : Fin 5) : ℝ := scaleAt i * x i

/-- Normalization of the order n coefficient for integer computations. -/
def weight (n : ℕ) := D^(2*n+2) * 2^n * n.factorial

lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  have := D_pos
  have := n.factorial_pos
  positivity

namespace Table

/-- Fill n slots successively. Each entry uses the previously filled slots. -/
def fill {R : Type} (z : R) (g : (ℕ → R) → ℕ → R) : ℕ → ℕ → R
  | 0 => fun _ => z
  | n+1 =>
    let f := fill z g n
    fun i => if i = n then g f n else f i

lemma fill_apply {R : Type} {z : R} {g : (ℕ → R) → ℕ → R} {i n : ℕ} (hi : i < n) :
    fill z g n i = g (fill z g i) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fill]
    by_cases h : i = n
    · subst i
      exact if_pos rfl
    exact (if_neg h).trans (ih (by omega))

variable {R : Type} [Zero R] [One R] [Add R] [Sub R] [Mul R] [SMul ℤ R]

/-- Scaled moments and two auxiliary coordinates of the Jacobi recurrence. -/
def jac (p : Triple R) : ℕ → R × R × R
  | 0 => (1,0,0)
  | n+1 =>
    let t := jac p n
    (t.2.1, ((↑(D^2 : ℕ):ℤ) • t.1 + p.a * t.2.1) + p.b * t.2.2, t.2.1 + p.c * t.2.2)

def moments (p : Triple R) : ℕ → R := fill 0 (fun _ n => (jac p n).1) 19

def total (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n+1 => total f n + f n

/-- Double Leibniz sum. For a=0 the term containing the unknown next quotient
coefficient is removed. For a=1 the full product is taken. -/
def product (p : Triple R) (T : ℕ → ℕ → R) (a k l : ℕ) : R :=
  total (fun i => total (fun j => if a+i+j = 0 then 0 else
    (↑(k.choose i * l.choose j : ℕ) : ℤ) • (moments p (a+2*i+j) * T (k-i) (l-j)))
    (l+1)) (k+1)

def row (p : Triple R) (T : ℕ → ℕ → R) (k : ℕ) : ℕ → R :=
  fill 0 (fun prev l => moments p (2*k+l+1) -
    product p (fun i => if i = k then prev else T i) 0 k l) (17-2*k)

def ratios (p : Triple R) : ℕ → ℕ → R := fill (fun _ => 0) (row p) 9

def loss (p : Triple R) (k l : ℕ) : R :=
  moments p (2*k+l+2) - product p (ratios p) 1 k l

def integrated (p : Triple R) (n : ℕ) : R :=
  total (fun k => ((-1:ℤ)^k * n.choose k) • loss p k (2*(n-k))) (n+1)

def difference (x : Fin 5 → R) (n : ℕ) : R :=
  integrated (left x) n - integrated (right x) n

end Table


end Three

end MMSE
