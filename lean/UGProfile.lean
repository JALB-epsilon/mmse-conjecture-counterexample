import UGAffine

/-! # How the log profile transforms under displacement and scaling -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}

lemma affine_cost {S : Finset ℝ} {f g : ℝ → ℝ} (ha : 0 < a)
    (hg : ∀ x ∈ S, g (affine c a x) = u*f x) (r : ℝ) :
    atPoint (S.image (affine c a)) g (affine c a r) = u*a^2 * atPoint S f r := by
  rw [atPoint,atPoint,Finset.sum_image (affine_injective ha c).injOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hg x hx,affine,affine]
  ring

lemma affine_energy {S : Finset ℝ} {f g : ℝ → ℝ} (ha : 0 < a) (hu : 0 < u)
    (hf : ∀ x ∈ S, 0 < f x) (hg : ∀ x ∈ S, g (affine c a x) = u*f x) :
    energy (S.image (affine c a)) g = u*a^2 * energy S f := by
  let T := S.image (affine c a)
  have hp (x : ℝ) (hx : x ∈ T) : 0 < g x := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [hg z hz]
    exact mul_pos hu (hf _ hz)
  refine le_antisymm ((energy_min hp _).trans_eq (affine_cost ha hg (MMSE.center S f))) ?_
  let r := (MMSE.center T g - c)/a
  refine (mul_le_mul_of_nonneg_left (energy_min hf r) (by positivity : 0 ≤ u*a^2)).trans_eq ?_
  rw [← affine_cost ha hg, show affine c a r = MMSE.center T g from affine_inverse ha c _]
  rfl

lemma copy_scores (P : Cloud) (c : ℝ) (ha : 0 < a) (hu : 0 < u)
    (hs : 0 < s) (t x : ℝ) :
    scores (copyCloud P c ha hu).w s (√s*c+t) (affine c a x) =
      u * scores P.w (s*a^2) t x := by
  rw [scores,scores,copy_weight,K_eq,K_eq,Real.sqrt_mul hs.le, Real.sqrt_sq ha.le,
    affine,show √s*c+t-√s*(c+a*x) = t-√s*a*x by ring]
  ring

lemma copy_value (P : Cloud) (c : ℝ) (ha : 0 < a) (hu : 0 < u) (hs : 0 < s) :
    (copyCloud P c ha hu).value s = u*a^2 * P.value (s*a^2) := by
  rw [Cloud.value,Cloud.value,blockMM,blockMM,
    ← integral_add_left_eq_self (blockRisk (copyCloud P c ha hu).S
      (copyCloud P c ha hu).w s) (√s*c),← integral_const_mul]
  refine integral_congr_ae <| ae_of_all _ fun t => ?_
  dsimp only
  rw [blockRisk,blockRisk,copy_support]
  exact affine_energy ha hu (scores_pos P.pos _ _) (fun x _ => copy_scores P c ha hu hs t x)

def dilation (y : ℝ) := Real.exp (-y/2)

lemma dilation_pos (y : ℝ) : 0 < dilation y := Real.exp_pos _

lemma copy_profile (P : Cloud) (c y : ℝ) (hu : 0 < u) (x : ℝ) :
    (copyCloud P c (dilation_pos y) hu).profile x = u * P.profile (x-y) := by
  have hs : Real.exp x * dilation y ^ 2 = Real.exp (x-y) := by
    rw [dilation,sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [Cloud.profile,copy_value _ _ _ _ (Real.exp_pos _),Cloud.profile,hs,← hs]
  ring

end Placement

end Inverse

end MMSE
