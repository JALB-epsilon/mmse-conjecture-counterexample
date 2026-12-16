import MSites

/-! # Incident edges shorter than twice the separation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def closePair (μ : Measure ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ μ.support ∧ z.2 ∈ μ.support ∧ z.1 < z.2 ∧ z.2-z.1 < 2*d}

abbrev Edge (μ : Measure ℝ) (d : ℝ) := ↥(closePair μ d)

namespace Edge
variable (e : Edge μ d)

def L := e.val.1
def R := e.val.2
def gap := R e-L e
def p := mass μ (L e)
def q := mass μ (R e)
def w := √(p e*q e)
def ratio := Real.log (p e/q e)

omit [IsProbabilityMeasure μ] in
lemma left : L e ∈ μ.support := e.property.1
omit [IsProbabilityMeasure μ] in
lemma right : R e ∈ μ.support := e.property.2.1
omit [IsProbabilityMeasure μ] in
lemma ordered : L e < R e := e.property.2.2.1
omit [IsProbabilityMeasure μ] in
lemma short : gap e < 2*d := e.property.2.2.2
omit [IsProbabilityMeasure μ] in
lemma len (H : Spaced μ d) : d ≤ gap e := H _ (left e) _ (right e) (ordered e)
omit [IsProbabilityMeasure μ] in
lemma gap_pos : 0 < gap e := sub_pos.mpr (ordered e)

lemma p_pos (H : Spaced μ d) (hd : 0 < d) : 0 < p e := H.positive hd (left e)
lemma q_pos (H : Spaced μ d) (hd : 0 < d) : 0 < q e := H.positive hd (right e)
lemma w_pos (H : Spaced μ d) (hd : 0 < d) : 0 < w e :=
  Real.sqrt_pos.mpr (mul_pos (p_pos e H hd) (q_pos e H hd))

omit [IsProbabilityMeasure μ] in
lemma amgm : w e ≤ (p e+q e)/2 := by
  have hp : 0 ≤ p e := mass_nonneg _ _
  have hq : 0 ≤ q e := mass_nonneg _ _
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (p e-q e)]⟩

omit [IsProbabilityMeasure μ] in
lemma ext {e f : Edge μ d} (hl : L e = L f) (hr : R e = R f) : e = f :=
  Subtype.ext (Prod.ext hl hr)
end Edge

namespace Spaced
open Edge
variable (H : Spaced μ d)
include H
omit [IsProbabilityMeasure μ] in
lemma L_inj : Function.Injective (L (μ:=μ) (d:=d)) := by
  intro e f hl
  apply Edge.ext hl
  have h1 := len e H
  have h2 := len f H
  have h3 := short e
  have h4 := short f
  unfold gap at *
  rcases lt_trichotomy (R e) (R f) with h|h|h
  · linarith [H _ (right e) _ (right f) h]
  · exact h
  linarith [H _ (right f) _ (right e) h]

omit [IsProbabilityMeasure μ] in
lemma R_inj : Function.Injective (R (μ:=μ) (d:=d)) := by
  intro e f hr
  refine Edge.ext ?_ hr
  have h1 := len e H
  have h2 := len f H
  have h3 := short e
  have h4 := short f
  unfold gap at *
  rcases lt_trichotomy (L e) (L f) with h|h|h
  · linarith [H _ (left e) _ (left f) h]
  · exact h
  linarith [H _ (left f) _ (left e) h]

omit [IsProbabilityMeasure μ] in
lemma edges (hd : 0 < d) : Countable (Edge μ d) := by
  haveI := (H.countable hd).to_subtype
  exact Function.Injective.countable (f:=fun e : Edge μ d => (⟨L e,left e⟩ : μ.support))
    (fun _ _ h => H.L_inj (congrArg Subtype.val h))

lemma endpoints (hd : 0 < d) :
    Summable (p (μ:=μ) (d:=d)) ∧ Summable (q (μ:=μ) (d:=d)) :=
  ⟨(H.masses hd).summable.comp_injective H.L_inj,
    (H.masses hd).summable.comp_injective H.R_inj⟩

lemma weights (hd : 0 < d) : Summable (w (μ:=μ) (d:=d)) := by
  obtain ⟨hp,hq⟩ := H.endpoints hd
  exact Summable.of_nonneg_of_le (fun e => (w_pos e H hd).le) amgm ((hp.add hq).div_const 2)

omit [IsProbabilityMeasure μ] in
lemma unique_cross {e f : Edge μ d} (he : L e < x ∧ x < R e) (hf : L f < x ∧ x < R f) :
    e = f := by
  apply H.L_inj
  have h1 := short e
  have h2 := short f
  unfold gap at *
  rcases lt_trichotomy (L e) (L f) with h|h|h
  · linarith [H _ (left e) _ (left f) h,H _ (left f) _ (right e) (hf.1.trans he.2)]
  · exact h
  linarith [H _ (left f) _ (left e) h,H _ (left e) _ (right f) (he.1.trans hf.2)]
end Spaced


end MMSE
