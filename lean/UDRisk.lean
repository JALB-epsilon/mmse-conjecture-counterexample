import UDTail

/-! # Complex spacing and variation estimates for finite clouds -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {P Q : Cloud} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → Cloud}

namespace Cloud.Controlled

open ProfileBound

/-- Spacing controls every nonzero site term after centering at a nearest atom. -/
theorem B_spacing (hP : P.Controlled A) (hs : Sector A s) (hd : 0 ≤ d)
    (hsep : P.Spaced d) :
    ‖P.B s‖ ≤ 10^10 * A^4 * Real.exp (-‖s‖ * d^2/128) * P.total := by
  apply integrate hs (hP.R_integrable hs) (fun u hu => (P.pos u hu).le)
  intro y
  obtain ⟨v, hv, hn⟩ := P.exists_nearest y
  rw [hP.cross hs y v]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg s)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu' := site (u := u) (y := y) hs le_rfl
  have hv' := site hs (hn u hu)
  have hm := mean hP hs (y := y) hu le_rfl
  have he : d ≤ 2*|y-u| ∨ (u : ℂ) - v = 0 := by
    by_cases e : u = v
    · exact Or.inr (by rw [e, sub_self])
    · exact Or.inl (ProfileBound.far (hn u hu) (hsep u hu v hv e))
  simpa only [abs_of_pos (P.pos u hu)] using term hs hd (gap hu' hm) (gap hu' hv') he (P.w u)

theorem B_bound (hP : P.Controlled A) (hs : Sector A s) :
    ‖P.B s‖ ≤ 10^10 * A^4 * P.total := by
  simpa using hP.B_spacing hs (le_refl 0) (fun _ _ _ _ _ => abs_nonneg _)

private lemma diff_realization (hP : P.Controlled A) (hQ : Q.Controlled A)
    (hs : Sector A s) (he : P.S = Q.S) (y : ℝ) :
    P.R s y - Q.R s y =
      ∑ u ∈ P.S, ((P.w u - Q.w u : ℝ) : ℂ) *
        (ek s y u * ((u : ℂ) - P.m s y) * ((u : ℂ) - Q.m s y)) := by
  rw [hP.cross hs y (Q.m s y), hQ.cross hs y (P.m s y), ← he, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [Complex.ofReal_sub]; ring

/-- Equal supports give uniform Lipschitz control in total variation at every
signal in the sector. No upper bound on the support radius is needed. -/
theorem B_diff (hP : P.Controlled A) (hQ : Q.Controlled A)
    (hs : Sector A s) (he : P.S = Q.S) :
    ‖P.B s - Q.B s‖ ≤ 10^10 * A^4 * ∑ u ∈ P.S ∪ Q.S, |P.w u - Q.w u| := by
  rw [B, B, ← mul_sub, ← integral_sub (hP.R_integrable hs) (hQ.R_integrable hs), ← he,
    Finset.union_idempotent]
  have hh : ∀ y, ‖s‖ * ‖P.R s y - Q.R s y‖ ≤
      ProfileBound.cost A s 0 * ∑ u ∈ P.S, |P.w u - Q.w u| * gk (s.re/2) y u := by
    intro y
    rw [diff_realization hP hQ hs he]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg s)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu' := site (u := u) (y := y) hs le_rfl
    exact term hs (le_refl 0) (gap hu' (mean hP hs hu le_rfl))
      (gap hu' (mean hQ hs (he ▸ hu) le_rfl)) (.inl (by positivity)) _
  simpa using integrate (F := fun y => P.R s y - Q.R s y) hs
    ((hP.R_integrable hs).sub (hQ.R_integrable hs)) (fun _ _ => abs_nonneg _) hh


/-- The reference mean is arbitrary. Choosing the mean of a nearest group
annihilates its contribution to the interaction error. -/
private lemma interaction (hP : P.Controlled A) (hs : Sector A s) (hg : P.Groups I H)
    (hH : ∀ i ∈ I, (H i).Controlled A) (y : ℝ) (z : ℂ) :
    P.R s y - ∑ i ∈ I, (H i).R s y =
      ∑ i ∈ I, ∑ u ∈ (H i).S, ((H i).w u : ℂ) *
        (ek s y u * ((u : ℂ) - P.m s y) * ((H i).m s y - z)) := by
  rw [hP.cross hs y z, hg.sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(hH i hi).cross hs y (P.m s y), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Separation gives a bound proportional to the total mass, independent of
the number of groups. -/
theorem B_groups (hP : P.Controlled A) (hs : Sector A s) (hg : P.Groups I H)
    (hH : ∀ i ∈ I, (H i).Controlled A) (hd : 0 ≤ d)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ u ∈ (H i).S, ∀ v ∈ (H j).S, d ≤ |u-v|) :
    ‖P.B s - ∑ i ∈ I, (H i).B s‖ ≤
      10^10 * A^4 * Real.exp (-‖s‖*d^2/128) * P.total := by
  have hi : ∀ i ∈ I, Integrable ((H i).R s) := fun i hi => (hH i hi).R_integrable hs
  simp only [B, ← Finset.mul_sum]
  rw [← mul_sub, ← integral_finset_sum I hi,
    ← integral_sub (hP.R_integrable hs) (integrable_finset_sum I hi)]
  apply integrate hs ((hP.R_integrable hs).sub (integrable_finset_sum I hi))
    (fun u hu => (P.pos u hu).le)
  intro y
  obtain ⟨v, hv, hn⟩ := P.exists_nearest y
  obtain ⟨j, hj, hvj⟩ := hg.cover hv
  rw [Pi.sub_apply, interaction hP hs hg hH y ((H j).m s y), hg.sum_real]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg s)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hI => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg s)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hm := hg.mem hI hu
  have he : d ≤ 2 * |y-u| ∨ (H i).m s y - (H j).m s y = 0 := by
    by_cases e : i = j
    · exact Or.inr (by rw [e, sub_self])
    · exact Or.inl (ProfileBound.far (hn u hm) (hsep i hI j hj e u hu v hvj))
  have hu' := site (u := u) (y := y) hs le_rfl
  simpa only [abs_of_pos ((H i).pos u hu)] using term hs hd
    (gap hu' (mean hP hs hm le_rfl))
    (gap (mean (hH i hI) hs hu le_rfl) (mean (hH j hj) hs hvj (hn u hm))) he ((H i).w u)

end Cloud.Controlled

end Inverse

end MMSE
