import MLower

/-! # Controlling the error outside a short observation interval -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def near (s y d x : ℝ) := |y-√s*x| < √s*(2*d)/2

lemma nClose (hs : 1 ≤ s) (hx : near s y d x) (hz : near s y d z) :
    z-x < 2*d := by
  unfold near at hx hz
  obtain ⟨hx1,hx2⟩ := abs_lt.mp hx
  obtain ⟨hz1,hz2⟩ := abs_lt.mp hz
  have hp : 0 < √s := by positivity
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith

lemma nBetween (hx : near s y d x) (hz : near s y d z) (hl : x ≤ v) (hr : v ≤ z) :
    near s y d v := by
  unfold near at *
  obtain ⟨hx1,hx2⟩ := abs_lt.mp hx
  obtain ⟨hz1,hz2⟩ := abs_lt.mp hz
  exact abs_lt.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg s)],
    by linarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg s)]⟩

lemma far (hs : 1 ≤ s) (hd : 0 < d) (hv : near s y d v) (hx : ¬near s y d x) :
    K s x y*(x-v)^2 ≤ guard (2*d) s (x,y) := by
  unfold near at hx hv
  apply guard_point hs (by positivity) (not_lt.mp hx)
  rw [show √s*|x-v| = |√s*x-√s*v| by rw [←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg s)]]
  refine (abs_sub_le _ y _).trans ?_
  rw [abs_sub_comm (√s*x)]
  linarith

open Edge
namespace Spaced
variable (H : Spaced μ d)
include H

omit [IsProbabilityMeasure μ] in
lemma window_pair (hs : 1 ≤ s) (e : Edge μ d) (hl : near s y d (L e))
    (hr : near s y d (R e)) (hx : x ∈ μ.support) (h1 : x ≠ L e) (h2 : x ≠ R e) :
    ¬near s y d x := by
  intro hv
  have h := len e H
  have hb := short e
  unfold gap at h hb
  rcases h1.lt_or_gt with ha|ha
  · linarith [H _ hx _ (left e) ha,nClose hs hv hr]
  rcases h2.lt_or_gt with ha'|ha'
  · linarith [H _ (left e) _ hx ha,H _ hx _ (right e) ha']
  linarith [H _ (right e) _ hx ha',nClose hs hl hv]

omit H [IsProbabilityMeasure μ] in
lemma window_select (hs : 1 ≤ s) (hd : 0 < d) (y : ℝ) :
    (∃ e : Edge μ d, near s y d (L e) ∧ near s y d (R e)) ∨
      ∃ v, ∀ x ∈ μ.support, K s x y*(x-v)^2 ≤ guard (2*d) s (x,y) := by
  have hp : 0 < √s := by positivity
  by_cases ht : ∃ z ∈ μ.support, near s y d z
  · obtain ⟨z,hz,hz'⟩ := ht
    by_cases hx : ∃ x ∈ μ.support, near s y d x ∧ x ≠ z
    · obtain ⟨x,hx,hx',hne⟩ := hx
      rcases hne.lt_or_gt with h|h
      · exact Or.inl ⟨⟨(x,z),hx,hz,h,nClose hs hx' hz'⟩,hx',hz'⟩
      exact Or.inl ⟨⟨(z,x),hz,hx,h,nClose hs hz' hx'⟩,hz',hx'⟩
    refine Or.inr ⟨z,fun x h => ?_⟩
    by_cases he : x = z
    · subst x
      simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      exact guard_nonneg _ _ _
    exact far hs hd hz' (fun h' => hx ⟨x,h,h',he⟩)
  have h0 : near s y d (y/√s) := by
    rw [near,mul_div_cancel₀ _ hp.ne',sub_self,abs_zero]
    positivity
  exact Or.inr ⟨y/√s,fun x hx => far hs hd h0 (fun hv => ht ⟨x,hx,hv⟩)⟩

variable (hd : 0 < d) (hi : Integrable (fun x : ℝ => x^2) μ)
include hd hi

lemma upper_window (hs : 1 ≤ s)
    (hg : Integrable (fun x => guard (2*d) s (x,y)) μ) :
    risk μ s y ≤ shortRisk μ d s y + ∫ x, guard (2*d) s (x,y) ∂μ := by
  rcases window_select (μ:=μ) hs hd y with ⟨e,hl,hr⟩|⟨v,hv⟩
  · let P := W μ s y (L e)
    let Q := W μ s y (R e)
    let v := bary (L e) (R e) P Q
    have hp := H.W_pos hd (left e) s y
    have hq := H.W_pos hd (right e) s y
    obtain ⟨hv,hv'⟩ := bary_strict hp hq (ordered e)
    have hb : near s y d v := nBetween hl hr hv.le hv'.le
    let f := fun x => W μ s y x*(x-v)^2-mass μ x*guard (2*d) s (x,y)
    let S := ({L e,R e} : Finset ℝ)
    let g := fun x => W μ s y x*(x-v)^2
    have hF := (H.costs hd hi s y v).sub (H.integrate hd hg)
    have hG : HasSum (fun x => if x ∈ S then g x else 0) (pair s y e) := by
      have he : (∑ x ∈ S, if x ∈ S then g x else 0) = pair s y e := by
        rw [Finset.sum_congr rfl (g:=g) (fun i hi' => if_pos hi'),Finset.sum_pair (ordered e).ne]
        exact pair_tight hp hq _ _
      rw [←he]
      exact hasSum_sum_of_ne_finset_zero fun _ h => if_neg h
    have hfg (x) : f x ≤ if x ∈ S then g x else 0 := by
      split_ifs with hh
      · exact sub_le_self _ (mul_nonneg (mass_nonneg _ _) (guard_nonneg _ _ _))
      simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hh
      unfold f
      rw [W,mul_assoc,sub_nonpos]
      by_cases hx : x ∈ μ.support
      · exact mul_le_mul_of_nonneg_left
          (far hs hd hb (H.window_pair hs e hl hr hx hh.1 hh.2)) (mass_nonneg μ x)
      simp [mass_off hx]
    have hu := hasSum_le hfg hF hG
    exact (minimum hi s y v).trans (sub_le_iff_le_add.mp
      (hu.trans (H.singleton_cost hd hi e s y)))
  have hl : 0 ≤ shortRisk μ d s y := tsum_nonneg (fun _ => loss_nonneg _ _ _ _ _)
  refine (minimum hi s y v).trans ((integral_mono_ae (cost_int hi s y v) hg ?_).trans
    (le_add_of_nonneg_left hl))
  filter_upwards [Measure.support_mem_ae (μ:=μ)] with x hx using hv x hx
end Spaced


end MMSE
