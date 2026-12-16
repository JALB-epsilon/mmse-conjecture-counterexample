import ZMixed
import ZPShell

/-! # Reflection, common endpoint coordinates and normalized risk -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {S : Set ℂ} {a b c d t L : ℝ} {i k n : ℕ}
  {f g h : ℝ → ℂ → ℂ} {u v w : ℂ → ℂ} {z : ℂ}
  {X Y U V : Track} {P Q J K : TraceRow} {A B : Model}


namespace Model

lemma mirror_mirror (A : Model) : A.mirror.mirror = A := by
  cases A
  simp [mirror,Finset.image_image]

lemma mirror_moment (A : Model) (k : ℕ) (s z : ℂ) :
    A.mirror.moment k s z = (-1:ℂ)^k*A.moment k s (-z) := by
  unfold moment
  change (∑ x ∈ A.S.image Neg.neg, A.mirror.tilt s z x*(x:ℂ)^k) = _
  rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h),Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [tilt,mirror_p,neg_neg,Complex.ofReal_neg,neg_sq,neg_mul,mul_neg]
  rw [show -(x:ℂ) = (-1:ℂ)*(x:ℂ) by ring,mul_pow]
  ring

lemma mirror_cost (A : Model) (s z : ℂ) : A.mirror.cost s z = A.cost s (-z) := by
  simp [cost,mirror_moment]

lemma mirror_sym (A : Model) : A.mirror.sym = A.sym := by
  funext s z
  simp only [sym,mirror_cost,neg_neg,add_comm]

lemma SameEnds.mirrored (h : A.SameEnds B) : A.mirror.SameEnds B.mirror := by
  simpa only [SameEnds,mirror_R,mirror_p,neg_neg] using
    (show A.R = B.R ∧ A.p A.R = B.p B.R ∧ A.p (-A.R) = B.p (-B.R)
      from ⟨h.1,h.2.2,h.2.1⟩)

lemma SameEnds.edge_eq (h : A.SameEnds B) : B.edge = A.edge := by
  funext z k
  simp only [edge,tilt,h.2.1,h.2.2]
  rw [h.1]

lemma SameEnds.again (h : A.SameEnds B) (hp : A.p (-A.R) = A.p A.R) :
    A.SameEnds B.mirror := by
  simp only [SameEnds,mirror_R,mirror_p,neg_neg]
  exact ⟨h.1,hp.trans h.2.2,hp.symm.trans h.2.1⟩

lemma Valid.reverse (h : A.Valid S) : A.mirror.Valid S :=
  ⟨h.2,by rw [mirror_mirror];exact h.1⟩

lemma same.symm (h : A.same B) : B.same A := by
  rcases h with h|h
  · exact .inl fun x => (h x).symm
  exact .inr fun x => by simpa using (h (-x)).symm

lemma same.reflect (h : A.same B.mirror) : A.same B := by
  rcases h with h|h
  · exact .inr h
  exact .inl fun x => by simpa using h x

lemma cost_scale (A : Model) (t : ℝ) (z : ℂ) :
    loss (A.data t z) = fac (-(A.R^2/2)) t*A.cost (-(t:ℂ)) z := by
  simp only [data,loss,cost,mul_sub]
  congr 1
  rw [mul_pow,pow_two (fac _ _),mul_assoc,mul_div_assoc]
  rw [mul_div_mul_left _ _ (fac_ne _ _)]

def normRisk (A : Model) (t : ℝ) (z : ℂ) :=
  loss (A.data t z)+loss (A.mirror.data t z)

lemma risk_scale (A : Model) (t : ℝ) (z : ℂ) :
    A.normRisk t z = fac (-(A.R^2/2)) t*A.sym (-(t:ℂ)) z := by
  rw [normRisk,cost_scale,cost_scale,mirror_R,mirror_cost,sym,mul_add]

lemma paired (hr : A.R = B.R) (t : ℝ) (z : ℂ) :
    A.normRisk t z - B.normRisk t z = fac (-(A.R^2/2)) t * error A B (-(t:ℂ)) z := by
  rw [risk_scale,risk_scale,hr,error,mul_sub]

lemma risk_limit (hs : IsCompact S) (h : A.Valid S) :
    Rapid S A.normRisk A.outerLoss :=
  ((A.data_limit hs).value hs h.1).add ((A.mirror.data_limit hs).value hs h.2)

end Model

end Low

end MMSE
