import MTransform

/-! # Centering the two weighted densities -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

lemma recover_mass (hp : 0 < p) (hq : 0 < q) :
    p = √(p*q)*Real.exp (Real.log (p/q)/2) ∧
    q = √(p*q)*Real.exp (-(Real.log (p/q)/2)) := by
  have hh : √(p*q) = Real.exp (Real.log (p*q)/2) := by
    rw [Real.exp_half,Real.exp_log (by positivity)]
  rw [hh,←Real.exp_add,←Real.exp_add,Real.log_mul hp.ne' hq.ne',Real.log_div hp.ne' hq.ne',
    show (Real.log p + Real.log q)/2+(Real.log p-Real.log q)/2 = Real.log p by ring,
    show (Real.log p + Real.log q)/2+-((Real.log p-Real.log q)/2) = Real.log q by ring,
    Real.exp_log hp,Real.exp_log hq]
  exact ⟨rfl,rfl⟩

lemma profiled (hc : 0 < c) (x z u : ℝ) :
    jointLoss x z (c*Real.exp (-u)) (c*Real.exp u) =
    (z-x)^2*c*profile u := by
  rw [jointLoss,profile,←mul_add,add_comm (Real.exp (-u)),mul_mul_mul_comm c _ c,
    ←Real.exp_add,neg_add_cancel,Real.exp_zero]
  field_simp

def centeredLoss (a w r s y : ℝ) :=
  a^2*(w*density y*Real.exp (-s*rate a))*profile ((√s*a*y-r)/2)

lemma center_pair (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s) (x z y : ℝ) :
    jointLoss x z (p*K s x (y+√s*((x+z)/2))) (q*K s z (y+√s*((x+z)/2))) =
    centeredLoss (z-x) (√(p*q)) (Real.log (p/q)) s y := by
  let a := z-x
  let r := Real.log (p/q)
  let c := √(p*q)*density y*Real.exp (-s*rate a)
  let u := (√s*a*y-r)/2
  have hc : 0 < c := mul_pos (mul_pos (by positivity) (density_pos _)) (Real.exp_pos _)
  have he : p*K s x (y+√s*((x+z)/2)) = c*Real.exp (-u) := by
    rw [K_eq]
    conv_lhs => lhs; rw [(recover_mass hp hq).1]
    unfold c density u rate a r
    rw [mul_mul_mul_comm,←Real.exp_add]
    simp only [mul_assoc,←Real.exp_add]
    congr 3
    linear_combination -((z-x)^2/8)*(Real.sq_sqrt hs)
  have he' : q*K s z (y+√s*((x+z)/2)) = c*Real.exp u := by
    rw [K_eq]
    conv_lhs => lhs; rw [(recover_mass hp hq).2]
    unfold c density u rate a r
    rw [mul_mul_mul_comm,←Real.exp_add]
    simp only [mul_assoc,←Real.exp_add]
    congr 3
    linear_combination -((z-x)^2/8)*(Real.sq_sqrt hs)
  rw [he,he']
  exact profiled hc x z u


end MMSE
