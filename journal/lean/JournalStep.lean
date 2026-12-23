import UDisproof

/-! # Proposition 3.3: one step of the iteration, with the position and the mass of the new atoms -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace MMSE.Inverse.Placement

variable {P Q : Cloud} {m n : ℕ} {d L : ℝ} {A B : Fin n → Cloud} {w t : Fin n → ℝ}

private def originCloud : Cloud :=
  ⟨{0}, fun x => if x = 0 then 1 else 0, by simp, by simp, by simp⟩

private lemma origin_packet (hL : 1000 ≤ L) (hd : 1 ≤ d) :
    Packet m d L originCloud originCloud := by
  have h : originCloud.total = 1 := by simp [Cloud.total,originCloud]
  have hc : originCloud.Controlled (1000*L) := by
    refine ⟨h.trans_le (by norm_num),?_⟩
    simp only [originCloud,Finset.mem_singleton]
    rintro _ rfl
    simp only [ite_true,Real.exp_le_one_iff]
    linarith
  have hs : originCloud.Spaced 1 := by simp [Cloud.Spaced,originCloud]
  have hn : ∀ x ∈ originCloud.S, |x - 0| ≤ d := by
    simpa [originCloud] using (show 0 ≤ d by linarith)
  exact ⟨h,h,hc,hc,hs,hs,hn,hn,fun _ _ => rfl⟩

/-- If the synthesis is empty, add the same weighted point to both sides. -/
private lemma fill_batch (hL : 1000 ≤ L) (hd : 1 ≤ d) (h : Batch m d L A B w t) :
    ∃ (k : ℕ) (U V : Fin k → Cloud) (u v : Fin k → ℝ), Nonempty (Fin k) ∧
      Batch m d L U V u v ∧ batchProfile U V u v = batchProfile A B w t := by
  cases n with
  | succ n => exact ⟨_,A,B,w,t,⟨0⟩,h,rfl⟩
  | zero =>
    refine ⟨1,fun _ => originCloud,fun _ => originCloud,fun _ => Real.exp (-2000*L),
      fun _ => 0,⟨0⟩,⟨?_,?_,?_,?_,fun _ => origin_packet hL hd⟩,?_⟩
    · simp only [Nat.cast_one,Real.one_le_exp_iff]
      linarith
    · simp only [Fin.sum_univ_one,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
      linarith
    · intro i
      exact le_abs_self _
    · intro i
      rw [abs_zero]
      linarith
    · funext z
      simp [batchProfile]

/-- The weights change only at sites between `2 e^{L/4}` and `e^{L/3}`. -/
lemma added_range (hL : 1000 ≤ L) (P : Cloud) (h : Batch m d L A B w t)
    (near : ∀ i, ∀ x ∈ (row P h i).S, |x - site L i| ≤ radius L) {u : ℝ}
    (hu : (attach P h).w u ≠ P.w u) :
    2 * Real.exp (L/4) ≤ u ∧ u ≤ Real.exp (L/3) := by
  have hs : (attach P h).w u = P.w u + ∑ i : Fin n, (row P h (some i)).w u := by
    change (∑ i, (row P h i).w u) = _
    rw [Fintype.sum_option]
    rfl
  have hex : ∃ i : Fin n, (row P h (some i)).w u ≠ 0 := by
    by_contra! hz
    exact hu (by rw [hs, Finset.sum_eq_zero fun i _ => hz i, add_zero])
  obtain ⟨i, hi⟩ := hex
  have hm : u ∈ (row P h (some i)).S := by_contra fun hn => hi ((row P h (some i)).off u hn)
  have hn := abs_le.mp (near (some i) u hm)
  have hd : 0 < distance L := Real.exp_pos _
  have h1 : (1:ℝ) ≤ (slot (some i) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le i.val)
  have hc : 3 * distance L ≤ site L (some i) := by
    unfold site
    nlinarith
  have hr := small_radius hL
  change 2 * distance L ≤ u ∧ _
  exact ⟨by linarith [hn.1], (le_abs_self u).trans (groups_bound hL h.card near (some i) u hm)⟩

/-- One step of the iteration. `Prepared` and `Small` are the conditions of Definition 3.1. -/
theorem one_step : ∀ᶠ L : ℝ in atTop, ∀ P Q : Cloud, Prepared 1000000 L P Q →
    Small (P.profile - Q.profile) (Real.exp (-L)) → P.total + Real.exp (-L/5) ≤ 2 →
    ∃ P' Q' : Cloud, Prepared 1000000 (1000*L) P' Q' ∧
      Small (P'.profile - Q'.profile) (Real.exp (-(1000*L))) ∧
      P.Extends P' ∧ Q.Extends Q' ∧
      (∀ u, P'.w u ≠ P.w u → 2 * Real.exp (L/4) ≤ u ∧ u ≤ Real.exp (L/3)) ∧
      (∀ u, Q'.w u ≠ Q.w u → 2 * Real.exp (L/4) ≤ u ∧ u ≤ Real.exp (L/3)) ∧
      (∀ u ∈ P.S ∪ Q.S, |u| < 2 * Real.exp (L/4)) ∧
      Real.exp (-2000*L) ≤ P'.total - P.total ∧ P'.total - P.total ≤ Real.exp (-9*L/10) ∧
      Q'.total - Q.total = P'.total - P.total := by
  obtain ⟨d, ⟨p⟩⟩ := exists_pattern 1000000 (by norm_num)
  filter_upwards [unbounded_synthesis p, interaction_estimate (m := 1000000) le_rfl sector_conversion,
    eventually_ge_atTop (1000:ℝ), eventually_ge_atTop (100*d)] with L hs hi hL hD P Q ready small mass
  have hd : d ≤ Real.exp (L/100) := by linarith only [hD, Real.add_one_le_exp (L/100)]
  obtain ⟨k, U, V, a, b, hh₀, ha⟩ := hs P Q ready small
  obtain ⟨n, A, B, w, t, ⟨i⟩, h, eq₀⟩ := fill_batch hL p.radius hh₀
  rw [← eq₀] at ha
  have hp := attach_ready hL hd ready mass h
  have hm := row_matched hL hd ready h
  have hh := hp.left
  have hk := hp.right
  rw [show 5*(1000*L) = 5000*L by ring] at hh hk
  have hx := hi n (row P h) (row Q (swap_batch h)) h.card hh hk
    (row_controlled hL ready.left h) (row_controlled hL ready.right (swap_batch h))
    (groups_separate hL fun i => (hm i).left) (groups_separate hL fun i => (hm i).right) hm
  have eq : interaction (row P h) (row Q (swap_batch h)) +
      (P.profile - Q.profile + batchProfile A B w t) =
      (attach P h).profile - (attach Q (swap_batch h)).profile := by
    funext z
    simp only [interaction, attach, Pi.add_apply, Pi.sub_apply, row_diff, sub_add_cancel]
  have hb := (hx.add ha).mono (stage_error hL)
  rw [eq] at hb
  refine ⟨_, _, hp, hb, attach_extends P h, attach_extends Q (swap_batch h),
    fun u => added_range hL P h fun i => (hm i).left,
    fun u => added_range hL Q (swap_batch h) fun i => (hm i).right, ?_, ?_, ?_, ?_⟩
  · have hlt : Real.exp (L/3000) < 2 * Real.exp (L/4) := by
      have h1 : Real.exp (L/3000) ≤ Real.exp (L/4) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (L/4)]
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · simpa only [sub_zero] using (ready.matched.left u hu).trans_lt hlt
    · simpa only [sub_zero] using (ready.matched.right u hu).trans_lt hlt
  · rw [attach_total, add_sub_cancel_left]
    exact (h.floor i).trans (Finset.single_le_sum (f := fun i => |w i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [attach_total, add_sub_cancel_left]
    exact h.budget
  · rw [attach_total, attach_total, add_sub_cancel_left, add_sub_cancel_left]

#print axioms one_step
end MMSE.Inverse.Placement
