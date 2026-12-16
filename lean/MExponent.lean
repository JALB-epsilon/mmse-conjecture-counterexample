import MWindow

/-! # The exponential lower rate from an arbitrary pair of support points -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

lemma local_lower (hi : Integrable (fun x : ℝ => x^2) μ)
    (h1 : u-h ∈ μ.support) (h2 : u+h ∈ μ.support)
    (hδ : 0 < δ) (hh : 2*δ ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℝ in atTop, c*Real.exp (-s*((h+2*δ)^2/2)) ≤ mmse μ s := by
  let m := min (μ.real (win (u-h) δ)) (μ.real (win (u+h) δ))
  have hm : 0 < m := lt_min (win_mass h1 hδ) (win_mass h2 hδ)
  refine ⟨2*m*(√(2*π))⁻¹*δ^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 0,(Real.tendsto_sqrt_atTop.atTop_mul_const hδ).eventually
    (eventually_ge_atTop 1)] with s hs hv
  have ht : volume (win (√s*u) 1) ≠ ∞ := by
    rw [win,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hw := on_set (risk_int hi s) (risk_nonneg μ s) measurableSet_Ioo ht
    (fun _ hy => risk_bound hi hs hδ hh hy hv)
  unfold win at hw
  rw [Real.volume_real_Ioo,show √s*u+1-(√s*u-1) = 2 by ring,max_eq_left (by norm_num)] at hw
  exact le_trans (le_of_eq (by unfold m floorK win;ring)) hw

lemma rate_compare (hc : 0 < c) (h : a < b) (C : ℝ) :
    ∀ᶠ s : ℝ in atTop, C*Real.exp (-s*b) < c*Real.exp (-s*a) := by
  have hv := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (sub_pos.mpr h))
  have hw := hv.const_mul C
  rw [mul_zero] at hw
  filter_upwards [hw.eventually (eventually_lt_nhds hc)] with s hs
  rw [show -s*b = -(s*(b-a))+(-s*a) by ring,Real.exp_add,←mul_assoc]
  exact mul_lt_mul_of_pos_right hs (Real.exp_pos _)

theorem support_rate (hi : Integrable (fun x : ℝ => x^2) μ)
    (ha : a ∈ μ.support) (hb : b ∈ μ.support) (hab : a < b) (hd : b-a < d) (C : ℝ) :
    ∀ᶠ s : ℝ in atTop, C*Real.exp (-s*(d^2/8)) < mmse μ s := by
  let u := (a+b)/2
  let h := (b-a)/2
  have hh : 0 < h := by unfold h;linarith
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (half_pos hh)
    (show 0 < (d/2-h)/2 by unfold h;linarith))
  have h1 : u-h ∈ μ.support := by rw [show u-h=a by unfold u h;ring];exact ha
  have h2 : u+h ∈ μ.support := by rw [show u+h=b by unfold u h;ring];exact hb
  obtain ⟨c,hc,hv⟩ := local_lower hi h1 h2 hδ (by linarith [(lt_min_iff.mp hδ').1])
  have hlt : h+2*δ < d/2 := by linarith [(lt_min_iff.mp hδ').2]
  have h3 : (h+2*δ)^2/2 < d^2/8 := by
    nlinarith [sq_lt_sq' (show -(d/2) < h+2*δ by linarith) hlt]
  filter_upwards [rate_compare hc h3 C,hv] with s h4 h5 using h4.trans_le h5

def Spaced (μ : Measure ℝ) (d : ℝ) :=
  ∀ a ∈ μ.support, ∀ b ∈ μ.support, a < b → d ≤ b-a

lemma spaced_of_bound (hi : Integrable (fun x : ℝ => x^2) μ)
    (hf : ∃ᶠ s : ℝ in atTop, c*Real.exp (-s*(d^2/8)) ≥ mmse μ s) : Spaced μ d := by
  intro a ha b hb hab
  by_contra! hlt
  obtain ⟨_,hl,hg⟩ := (hf.and_eventually (support_rate hi ha hb hab hlt c)).exists
  exact hg.not_ge hl


end MMSE
