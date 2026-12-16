import AYKernel

/-! # The certified equations in unscaled Jacobi coordinates -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

def left9 (x : Nine) := left (trunk x)
def right9 (x : Nine) := right (trunk x)
def delta (x : Nine) (n : ℕ) := (left9 x).term n - (right9 x).term n

def other (p : Triple ℝ) (u v : ℝ) := p.a+p.c-u-v

def den (p : Triple ℝ) (x : ℝ) := p.b*(1+x*x)+p.quad x*p.quad x

def errors (x : Nine) : Nine :=
  ![delta x 3,delta x 4,delta x 5,delta x 6,
    (left9 x).cubic (x 5),(left9 x).cubic (x 6),
    (right9 x).cubic (x 7),(right9 x).cubic (x 8),
    (x 6-x 5)-(x 8-x 7)]

namespace Certificate

lemma evaluate (x : Nine) : Table.Compatible
    (fun (f : Nine → ℝ) (g : Point → ℝ) => f x = g (trunk x)) := by
  constructor
  · rfl
  · rfl
  · intro _ _ _ _ h k; exact congrArg₂ (· + ·) h k
  · intro _ _ _ _ h k; exact congrArg₂ (· - ·) h k
  · intro _ _ _ _ h k; exact congrArg₂ (· * ·) h k
  exact fun a _ _ h => congrArg (a • ·) h

lemma eval_gap (x : Nine) (n : ℕ) :
    Table.difference (trunk vars) n x = (weight n:ℝ) * delta x n := by
  have hv (i : Fin 5) : trunk vars i x = Witness.vars i (trunk x) := by
    fin_cases i <;> rfl
  have hh := (evaluate x).map_difference (x:=trunk vars) (y:=Witness.vars) hv n
  exact hh.trans ((Design.raw_difference (trunk x) n).trans
    (congrArg (fun r : ℝ => (weight n:ℝ)*r) (Design.raw_base _ n)))

lemma eval_root (x : Nine) (p : Triple ℝ) (i j k : Fin 9)
    (hb : vars i x = (D:ℝ)^2*p.b) (hc : vars j x = (D:ℝ)*p.c)
    (ha : vars 0 x = (D:ℝ)*p.a) (ht : vars k x = (D:ℝ)*x k) :
    rootPoly (vars 0) (vars i) (vars j) (vars k) x = ((D^3:ℕ):ℝ) * p.cubic (x k) := by
  simp only [rootPoly,squarePart,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,
    ha,hb,hc,ht,Triple.cubic,Triple.quad]
  simp only [zsmul_eq_mul]
  push_cast
  ring

lemma eval_equations (x : Nine) (i : Fin 9) : equations vars i x = units i * errors x i := by
  have hb : vars 1 x = (D:ℝ)^2*(left9 x).b := by simp [vars,scale9,unit9,left9,left,trunk]
  have hd : vars 3 x = (D:ℝ)^2*(right9 x).b := by simp [vars,scale9,unit9,right9,right,trunk]
  fin_cases i
  · exact eval_gap x 3
  · exact eval_gap x 4
  · exact eval_gap x 5
  · exact eval_gap x 6
  · exact eval_root x (left9 x) 1 2 5 hb rfl rfl rfl
  · exact eval_root x (left9 x) 1 2 6 hb rfl rfl rfl
  · exact eval_root x (right9 x) 3 4 7 hd rfl rfl rfl
  · exact eval_root x (right9 x) 3 4 8 hd rfl rfl rfl
  change (D:ℝ)*x 6-(D:ℝ)*x 5-((D:ℝ)*x 8-(D:ℝ)*x 7) = D*((x 6-x 5)-(x 8-x 7))
  ring

variable {x u : Nine}

lemma Contact.solved (h : Contact x) (i : Fin 9) : errors x i = 0 := by
  have hh := h.equation_zero i
  rw [eval_equations] at hh
  have hp := Nat.pos_of_mul_pos_left ((scale_eq i).trans_gt (weight_pos 6))
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_pos.mpr hp).ne'

lemma Contact.kernel (h : Contact x)
    (hd : ∀ i, Design.Stationary (fun t : ℝ => errors (x+t • u) i)) : u = 0 := by
  refine h.equation_kernel (fun i => ?_)
  simp only [eval_equations]
  exact (hd i).cmul _

end Certificate

end Sharp

end Three

end MMSE
