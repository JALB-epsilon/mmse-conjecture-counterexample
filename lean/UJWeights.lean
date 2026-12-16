import UJContour

/-! # Exponential coefficients from positive quadrature on the real segment -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line line_re line_im line_zero)

variable {j L : ℝ} {f : ℂ → ℂ} {n : ℕ}

def mode (f : ℂ → ℂ) (σ t : ℝ) (z : ℂ) :=
  f z * Complex.exp (freq σ 0 z * t)

lemma mode_int (hf : LocalHyp L j f) (σ t : ℝ) :
    IntervalIntegrable (fun x => mode f σ t (line x 0)) volume (j-200000) (j+200000) := by
  refine hor_int (by linarith) ?_
  intro x hx
  have hc := (hf.analytic (line x 0)
    (by rw [line_re]; exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (by rw [line_im]; norm_num)).continuousAt
  exact hc.mul (show ContinuousAt (fun z => Complex.exp (freq σ 0 z * t)) (line x 0)
    by unfold freq; fun_prop)

lemma mode_bound (hf : LocalHyp L j f) (σ t : ℝ) :
    ‖hor (mode f σ t) (j-200000) (j+200000) 0‖ ≤ Real.exp (-(97/100)*L)*400000 := by
  have he : (j+200000)-(j-200000) = 400000 := by ring
  rw [← he]
  apply hor_norm (by linarith)
  intro x hx
  rw [mode,norm_mul,exp_freq_norm,line_im,mul_zero,neg_zero,zero_mul,Real.exp_zero,mul_one,line_zero]
  exact hf.real x (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)

namespace Rule

variable (q : Rule L n)

def node (σ : ℝ) (i : Fin n) := σ*q.t i

def weight (f : ℂ → ℂ) (j σ : ℝ) (i : Fin n) :=
  normalizer * ((q.w i : ℂ) * hor (mode f σ (q.t i)) (j-200000) (j+200000) 0)

lemma node_bound {σ : ℝ} (hs : |σ| = 1) (i : Fin n) : |q.node σ i| ≤ L/10 := by
  rw [node,abs_mul,hs,one_mul,abs_of_nonneg (q.range i).1]
  exact (q.range i).2

lemma weight_bound (hf : LocalHyp L j f) (σ : ℝ) :
    (∑ i, ‖q.weight f j σ i‖) ≤ L/10 * (Real.exp (-(97/100)*L)*400000) := by
  rw [← q.total,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [weight,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (q.pos i)]
  exact (mul_le_of_le_one_left (by have := q.pos i; positivity) norm_normalizer).trans
    (mul_le_mul_of_nonneg_left (mode_bound hf _ _) (q.pos i))

lemma shifted_eq (f : ℂ → ℂ) (σ ω : ℝ) (z : ℂ) :
    q.shifted f σ ω z =
      ∑ i, (q.w i : ℂ) * (mode f σ (q.t i) z * Complex.exp (-I*q.node σ i*ω)) := by
  rw [shifted,kernel,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : freq σ ω z * q.t i = freq σ 0 z * q.t i + (-I*q.node σ i*ω) := by
    unfold freq node
    push_cast
    ring
  rw [he,Complex.exp_add,mode]
  ring

lemma mid_eq (hf : LocalHyp L j f) (σ ω : ℝ) :
    normalizer * q.mid f j σ ω =
      ∑ i, q.weight f j σ i * Complex.exp (-I*q.node σ i*ω) := by
  unfold mid hor
  simp_rw [q.shifted_eq]
  rw [intervalIntegral.integral_finset_sum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    erw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
    unfold weight hor
    simp only [mul_assoc]
    rfl
  · exact fun i _ => ((mode_int hf σ (q.t i)).mul_const _).const_mul _

def nodes := Fin.append (q.node 1) (q.node (-1))

def weights (f : ℂ → ℂ) (j : ℝ) :=
  Fin.append (q.weight f j 1) (q.weight f j (-1))

lemma nodes_bound (i : Fin (n+n)) : |q.nodes i| ≤ L/10 := by
  refine Fin.addCases ?_ ?_ i
  · intro a
    rw [nodes,Fin.append_left]
    exact q.node_bound (by norm_num) _
  · intro a
    rw [nodes,Fin.append_right]
    exact q.node_bound (by norm_num) _

lemma weights_bound (hf : LocalHyp L j f) :
    (∑ i, ‖q.weights f j i‖) ≤ 80000*L * Real.exp (-(97/100)*L) := by
  rw [Fin.sum_univ_add]
  simp only [weights,Fin.append_left,Fin.append_right]
  exact (add_le_add (q.weight_bound hf 1) (q.weight_bound hf (-1))).trans_eq (by ring)

lemma sum_eq (hf : LocalHyp L j f) (ω : ℝ) :
    (∑ i, q.weights f j i * Complex.exp (-I*q.nodes i*ω)) =
      normalizer * (q.mid f j 1 ω + q.mid f j (-1) ω) := by
  rw [Fin.sum_univ_add,mul_add,q.mid_eq hf,q.mid_eq hf]
  simp only [weights,nodes,Fin.append_left,Fin.append_right]

end Rule

end MMSE.Inverse.Local
