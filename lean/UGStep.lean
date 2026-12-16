import UGStage

/-! # Realization of a finite synthesis by extending two clouds -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}


/-- Difference between the interaction errors of two families of groups. -/
def interaction {n : ℕ} (H J : Option (Fin n) → Cloud) : ℝ → ℝ :=
  ((combine H).profile - (combine J).profile) -
    fun x => ∑ i, ((H i).profile x - (J i).profile x)

def InteractionEstimate (m : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (H J : Option (Fin n) → Cloud),
    (n:ℝ) ≤ Real.exp (L/100) →
    (combine H).Controlled (5000*L) → (combine J).Controlled (5000*L) →
    (∀ i, (H i).Controlled (5000*L)) → (∀ i, (J i).Controlled (5000*L)) →
    Separate H (distance L) → Separate J (distance L) →
    (∀ i, (H i).Matched (J i) (site L i) (radius L) m) →
    Small (interaction H J) (Real.exp (-2000*L))

def Initial (m : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∃ (M x ε : ℝ) (P Q : Cloud),
    0 < ε ∧ ε ≤ 1/8 ∧ State m M x ε L P Q

def Step (m : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (M x ε : ℝ) (P Q : Cloud),
    ε ≤ 1/8 → State m M x ε L P Q →
    ∃ P' Q' : Cloud, P.Extends P' ∧ Q.Extends Q' ∧ State m M x ε (1000*L) P' Q'

lemma stage_error (hL : 1000 ≤ L) :
    Real.exp (-2000*L) + Real.exp (-1500*L) ≤ Real.exp (-(1000*L)) := by
  have h1 := Real.exp_le_exp.mpr (show -2000*L ≤ -1500*L by linarith)
  have h2 : 2 ≤ Real.exp (500*L) := by linarith only [Real.add_one_le_exp (500*L),hL]
  calc
    _ ≤ 2 * Real.exp (-1500*L) := by linarith only [h1]
    _ ≤ Real.exp (500*L) * Real.exp (-1500*L) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma step_of_synthesis (syn : Synthesis Small m d) (inter : InteractionEstimate m) :
    Step m := by
  filter_upwards [syn,inter,eventually_ge_atTop (1000:ℝ),eventually_ge_atTop (100*d)]
    with L hs hi hL hD M x ε P Q he st
  have hd : d ≤ Real.exp (L/100) := by linarith only [hD,Real.add_one_le_exp (L/100)]
  obtain ⟨n,A,B,w,t,h,ha⟩ := hs P Q st.ready st.small
  have hp := attach_ready hL hd st.ready st.safe.mass h
  have hm := row_matched hL hd st.ready h
  have hh := hp.left
  have hk := hp.right
  rw [show 5*(1000*L) = 5000*L by ring] at hh hk
  have hx := hi n (row P h) (row Q (swap_batch h)) h.card hh hk
    (row_controlled hL st.ready.left h) (row_controlled hL st.ready.right (swap_batch h))
    (groups_separate hL fun i => (hm i).left)
    (groups_separate hL fun i => (hm i).right) hm
  refine ⟨_,_,attach_extends P h,attach_extends Q (swap_batch h),hp,
    attach_safe hL hd he st.ready st.safe h,?_⟩
  have eq : interaction (row P h) (row Q (swap_batch h)) +
      (P.profile - Q.profile + batchProfile A B w t) =
      (attach P h).profile - (attach Q (swap_batch h)).profile := by
    funext z
    simp only [interaction,attach,Pi.add_apply,Pi.sub_apply,row_diff,sub_add_cancel]
  have hb := (hx.add ha).mono (stage_error hL)
  rwa [eq] at hb


end Placement

end Inverse

end MMSE
