import UGRates
import UEMatch

/-! # Oriented packets and the full family of summands -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}

def chooseSide (P Q : Cloud) (u : ℝ) := if 0 ≤ u then P else Q

lemma swap_packet (h : Packet m d L P Q) : Packet m d L Q P :=
  ⟨h.massB,h.massA,h.right,h.left,h.spaceB,h.spaceA,
    h.matched.right,h.matched.left,fun j hj => (h.matched.moments j hj).symm⟩

lemma swap_batch (h : Batch m d L A B w t) : Batch m d L B A w t :=
  ⟨h.card,h.budget,h.floor,h.shift,fun i => swap_packet (h.packet i)⟩

lemma orient (h : Packet m d L P Q) (u : ℝ) :
    Packet m d L (chooseSide P Q u) (chooseSide Q P u) := by
  unfold chooseSide
  split
  · exact h
  exact swap_packet h

lemma oriented_diff (P Q : Cloud) (u x : ℝ) :
    |u| * (chooseSide P Q u).profile x - |u| * (chooseSide Q P u).profile x =
      u * (P.profile x - Q.profile x) := by
  by_cases h : 0 ≤ u
  · simp only [chooseSide,if_pos h,abs_of_nonneg h,mul_sub]
  simp only [chooseSide,if_neg h,abs_of_neg (lt_of_not_ge h)]
  ring

lemma weight_pos (h : Batch m d L A B w t) (i : Fin n) : 0 < |w i| :=
  (Real.exp_pos _).trans_le (h.floor i)

lemma weight_bound (h : Batch m d L A B w t) (i : Fin n) : |w i| ≤ allowance L :=
  (Finset.single_le_sum (f := fun i => |w i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans h.budget

def row (P : Cloud) (h : Batch m d L A B w t) : Option (Fin n) → Cloud
  | none => P
  | some i => copyCloud (chooseSide (A i) (B i) (w i)) (site L (some i))
      (dilation_pos (t i)) (weight_pos h i)

def attach (P : Cloud) (h : Batch m d L A B w t) := combine (row P h)

lemma row_mass (P : Cloud) (h : Batch m d L A B w t) (i : Fin n) :
    (row P h (some i)).total = |w i| := by
  rw [row,copy_total,(orient (h.packet i) (w i)).massA,mul_one]

lemma attach_total (P : Cloud) (h : Batch m d L A B w t) :
    (attach P h).total = P.total + ∑ i, |w i| := by
  rw [attach,combine_total,Fintype.sum_option]
  simp only [row_mass]
  rfl

lemma row_diff (P Q : Cloud) (h : Batch m d L A B w t) (x : ℝ) :
    (∑ j, ((row P h j).profile x - (row Q (swap_batch h) j).profile x)) =
      P.profile x - Q.profile x + batchProfile A B w t x := by
  rw [Fintype.sum_option,batchProfile,row,row]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row,row,copy_profile,copy_profile,oriented_diff]

lemma row_matched (hL : 1000 ≤ L) (hd : d ≤ Real.exp (L/100))
    (hp : Prepared m L P Q) (h : Batch m d L A B w t) (i : Option (Fin n)) :
    (row P h i).Matched (row Q (swap_batch h) i) (site L i) (radius L) m := by
  cases i with
  | none =>
    have he : site L (none : Option (Fin n)) = 0 := by simp [site,slot]
    rw [row,row,he]
    exact hp.matched.mono (Real.exp_le_exp.mpr (by linarith))
  | some i =>
    rw [row,row]
    exact (copy_matched (orient (h.packet i) (w i)).matched _ (dilation_pos (t i))
      (weight_pos h i)).mono (local_radius hd (h.shift i))

lemma row_controlled (hL : 1000 ≤ L) (hp : P.Controlled (5*L))
    (h : Batch m d L A B w t) (i : Option (Fin n)) :
    (row P h i).Controlled (5000*L) := by
  cases i with
  | none =>
    rw [row]
    exact ⟨hp.total_le,fun x hx =>
      le_trans (Real.exp_le_exp.mpr (by linarith)) (hp.floor x hx)⟩
  | some i =>
    refine ⟨by rw [row_mass]; linarith only [weight_bound h i,allowance_small hL],?_⟩
    intro x hx
    rw [row,copy_support] at hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [row,copy_weight]
    refine le_trans ?_ (mul_le_mul (h.floor i)
      ((orient (h.packet i) (w i)).left.floor z hz) (Real.exp_pos _).le (abs_nonneg _))
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith

lemma row_spaced (hL : 1000 ≤ L) (hp : P.Spaced (Real.exp (-L/3000)))
    (h : Batch m d L A B w t) (i : Option (Fin n)) :
    (row P h i).Spaced (Real.exp (-L/3)) := by
  cases i with
  | none =>
    rw [row]
    exact fun x hx z hz hxz => le_trans (Real.exp_le_exp.mpr (by linarith)) (hp x hx z hz hxz)
  | some i =>
    rw [row]
    intro x hx z hz hne
    exact (local_spacing hL (h.shift i)).trans
      (copy_spaced (orient (h.packet i) (w i)).spaceA _ _ _ x hx z hz hne)

end Placement

end Inverse

end MMSE
