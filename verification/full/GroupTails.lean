import TheoremOne

/-! # A choice of the MMSE witnesses with divergent high moments

Keep one nonempty group at every stage of the construction. Its *total*
mass suffices. The distance bound and the positive affine changes of
variable retain divergence even after independent Gaussian smoothing.
The library's synthesis, error estimates and original witnesses are unchanged.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Inverse

open CloudLimit

/-- A convenient affine-invariant form of the tail conclusion. -/
def Heavy (μ : Measure ℝ) : Prop :=
  ∀ a b p : ℝ, 0 < a → 8000 ≤ p → ¬ Integrable (fun x : ℝ => |a*x+b| ^ p) μ

namespace Placement

variable {P Q : Cloud} {m n : ℕ} {d L : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}

/-- A remote group whose weights survive in the larger cloud. -/
def Distant (L : ℝ) (P : Cloud) : Prop :=
  ∃ G : Cloud, G.Extends P ∧ Real.exp (-2000*L) ≤ G.total ∧
    ∀ x ∈ G.S, 2 * distance L ≤ |x|

lemma distant_row (hL : 1000 ≤ L) (P : Cloud) (h : Batch m d L A B w t) (i : Fin n)
    (near : ∀ x ∈ (row P h (some i)).S, |x - site L (some i)| ≤ radius L) :
    Distant L (attach P h) := by
  refine ⟨row P h (some i),combine_extends _ _,(h.floor i).trans_eq (row_mass P h i).symm,?_⟩
  intro x hx
  have hs := sites_apart (n:=n) L (i:=some i) (j:=none) (by simp)
  rw [show site L (none : Option (Fin n)) = 0 by simp [site,slot],sub_zero] at hs
  have ht := abs_sub_le (site L (some i)) x 0
  rw [sub_zero,sub_zero,abs_sub_comm (site L (some i)) x] at ht
  linarith only [ht,hs,near x hx,small_radius hL]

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
lemma fill_batch (hL : 1000 ≤ L) (hd : 1 ≤ d) (h : Batch m d L A B w t) :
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

/-- A summable function has arbitrarily small sums outside a finite set.
Every late group instead contributes at least a fixed positive amount. -/
lemma heavy_of_rows {P : ℕ → Cloud} {C β : ℝ} {L : ℕ → ℝ} (h : Bounds P C)
    (hb : 0 < β) (ht : Tendsto L atTop atTop)
    (hg : ∀ n, Distant (L n) (P (n+1))) : Heavy (law P β) := by
  intro a b p ha hp hi
  have hp' : 0 ≤ p := by linarith
  have hpos : 0 < β * (a/2)^p := by positivity
  obtain ⟨F,hF⟩ := summable_iff_vanishing.mp (h.sum_integral hb hi).summable
    (Iio (β * (a/2)^p)) (Iio_mem_nhds hpos)
  have ht' : Tendsto (fun n => distance (L n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (ht.atTop_div_const (by norm_num : (0:ℝ)<4))
  have hf : ∀ᶠ n in atTop, ∀ x ∈ F, |x| < distance (L n) :=
    F.eventually_all.mpr (fun x _ => ht'.eventually (eventually_gt_atTop |x|))
  obtain ⟨n,hn1,hn2,hn3⟩ := ((ht'.eventually (eventually_ge_atTop 1)).and
    ((ht'.eventually (eventually_ge_atTop (2 * |b| / a))).and hf)).exists
  obtain ⟨G,hg',hm,hd⟩ := hg n
  have hfar (x : ℝ) (hx : x ∈ G.S) : distance (L n) ≤ |x| := by
    linarith only [hn1,hd x hx]
  have hdis : Disjoint G.S F := Finset.disjoint_left.mpr
    (fun {x} hx hy => (hfar x hx).not_gt (hn3 x hy))
  have lower (x : ℝ) (hx : x ∈ G.S) :
      (a/2)^p * Real.exp (2000*L n) ≤ |a*x+b| ^ p := by
    have h1 := abs_sub (a*x+b) b
    rw [add_sub_cancel_right,abs_mul,abs_of_pos ha] at h1
    have h2 : a/2 * distance (L n) ≤ |a*x+b| := by
      linarith only [h1,(div_le_iff₀ ha).mp hn2,mul_le_mul_of_nonneg_left (hfar x hx) ha.le]
    have hh : 0 < distance (L n) := Real.exp_pos _
    calc
      _ = (a/2)^p * (distance (L n))^(8000:ℝ) := by
        rw [distance,← Real.exp_mul,show L n/4*8000 = 2000*L n by ring]
      _ ≤ (a/2)^p * (distance (L n))^p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hp) (by positivity)
      _ = (a/2 * distance (L n))^p := (Real.mul_rpow (by positivity) hh.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 hp'
  apply (show (∑ x ∈ G.S, β * CloudLimit.weight P x * |a*x+b|^p) < β * (a/2)^p from hF _ hdis).not_ge
  calc
    _ = β * Real.exp (-2000*L n) * ((a/2)^p * Real.exp (2000*L n)) := by
      rw [show -2000*L n = -(2000*L n) by ring,Real.exp_neg]
      field_simp
    _ ≤ β * G.total * ((a/2)^p * Real.exp (2000*L n)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hb.le) (by positivity)
    _ = ∑ x ∈ G.S, β * G.w x * ((a/2)^p * Real.exp (2000*L n)) := by
      rw [Cloud.total, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hg' x).trans (h.le _ x)) hb.le)
        (lower x hx) (by positivity) (mul_nonneg hb.le (h.nn x))

/-- A stage retaining a lower bound on a whole group on each side. -/
def WideStep (m : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (M x ε : ℝ) (P Q : Cloud),
    ε ≤ 1/8 → State m M x ε L P Q →
    ∃ P' Q' : Cloud, P.Extends P' ∧ Q.Extends Q' ∧
      Distant L P' ∧ Distant L Q' ∧ State m M x ε (1000*L) P' Q'

lemma wide_step (hd₀ : 1 ≤ d) (syn : Synthesis Small m d) (inter : InteractionEstimate m) :
    WideStep m := by
  filter_upwards [syn,inter,eventually_ge_atTop (1000:ℝ),eventually_ge_atTop (100*d)]
    with L hs hi hL hD M x ε P Q he st
  have hd : d ≤ Real.exp (L/100) := by linarith only [hD,Real.add_one_le_exp (L/100)]
  obtain ⟨k,U,V,u,v,hh₀,ha⟩ := hs P Q st.ready st.small
  obtain ⟨n,A,B,w,t,⟨i⟩,h,eq₀⟩ := fill_batch hL hd₀ hh₀
  rw [← eq₀] at ha
  have hp := attach_ready hL hd st.ready st.safe.mass h
  have hm := row_matched hL hd st.ready h
  have hh := hp.left
  have hk := hp.right
  rw [show 5*(1000*L) = 5000*L by ring] at hh hk
  have hx := hi n (row P h) (row Q (swap_batch h)) h.card hh hk
    (row_controlled hL st.ready.left h) (row_controlled hL st.ready.right (swap_batch h))
    (groups_separate hL fun i => (hm i).left)
    (groups_separate hL fun i => (hm i).right) hm
  refine ⟨_,_,attach_extends P h,attach_extends Q (swap_batch h),
    distant_row hL P h i (hm (some i)).left,
    distant_row hL Q (swap_batch h) i (hm (some i)).right,hp,
    attach_safe hL hd he st.ready st.safe h,?_⟩
  have eq : interaction (row P h) (row Q (swap_batch h)) +
      (P.profile - Q.profile + batchProfile A B w t) =
      (attach P h).profile - (attach Q (swap_batch h)).profile := by
    funext z
    simp only [interaction,attach,Pi.add_apply,Pi.sub_apply,row_diff,sub_add_cancel]
  have hb := (hx.add ha).mono (stage_error hL)
  rwa [eq] at hb

lemma wide_iterate (first : Initial m) (next : WideStep m) :
    ∃ (M x ε : ℝ) (L : ℕ → ℝ) (P Q : ℕ → Cloud),
      0 < ε ∧ Tendsto L atTop atTop ∧
      (∀ n, (P n).Extends (P (n+1))) ∧ (∀ n, (Q n).Extends (Q (n+1))) ∧
      (∀ n, Distant (L n) (P (n+1)) ∧ Distant (L n) (Q (n+1))) ∧
      ∀ n, State m M x ε (L n) (P n) (Q n) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (next.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨L,⟨M,x,ε,P,Q,he,hε,h⟩,hL⟩ := (first.and (eventually_ge_atTop T)).exists
  let X := Stage m M x ε T
  let start : X := ⟨L,P,Q,hL,h⟩
  have hs (s : X) : ∃ r : X, s.level + 1 ≤ r.level ∧
      s.P.Extends r.P ∧ s.Q.Extends r.Q ∧
      Distant s.level r.P ∧ Distant s.level r.Q := by
    obtain ⟨nx,sl⟩ := hT _ s.large
    obtain ⟨P',Q',hp,hq,d₁,d₂,h'⟩ := nx M x ε s.P s.Q hε s.valid
    have h1 : s.level + 1 ≤ 1000*s.level := by linarith only [sl]
    exact ⟨⟨_,P',Q',s.large.trans (by linarith only [h1]),h'⟩,h1,hp,hq,d₁,d₂⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hs
  let g : ℕ → X := fun n => f^[n] start
  have hg (n : ℕ) : (g n).level + 1 ≤ (g (n+1)).level ∧
      (g n).P.Extends (g (n+1)).P ∧ (g n).Q.Extends (g (n+1)).Q ∧
      Distant (g n).level (g (n+1)).P ∧ Distant (g n).level (g (n+1)).Q := by
    rw [show g (n+1) = f (g n) from Function.iterate_succ_apply' f n start]
    exact hf _
  refine ⟨M,x,ε,fun n => (g n).level,fun n => (g n).P,fun n => (g n).Q,he,?_,
    fun n => (hg n).2.1,fun n => (hg n).2.2.1,fun n => (hg n).2.2.2,
    fun n => (g n).valid⟩
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro n
  change (n:ℝ) ≤ (g n).level
  induction n with
  | zero => exact (by norm_num : ((0:ℕ):ℝ) ≤ 1).trans (hT _ (g 0).large).2
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (add_le_add_left ih 1).trans (hg n).1

lemma wide_countable (first : Initial m) (next : WideStep m) (inv : Inversion Small) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧ Heavy μ ∧ Heavy ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨M,x,ε,L,P,Q,he,ht,hP,hQ,rows,h⟩ := wide_iterate first next
  have p : Bounds P (max M 2) := by
    refine ⟨hP,fun n => (h n).ready.left.total_le.trans (le_max_right _ _),?_⟩
    intro n
    have hr : 0 < reserve (L n) := Real.exp_pos _
    apply le_trans _ (le_max_left M 2)
    linarith only [hr,(h n).safe.secondP]
  have q : Bounds Q (max M 2) := by
    refine ⟨hQ,fun n => (h n).ready.right.total_le.trans (le_max_right _ _),?_⟩
    intro n
    have hr : 0 < reserve (L n) := Real.exp_pos _
    apply le_trans _ (le_max_left M 2)
    linarith only [hr,(h n).safe.secondQ]
  have heq : ∀ n, (P n).total = (Q n).total := fun n => (h n).ready.equal
  have hv (t : ℝ) : Tendsto (fun n => (P n).profile t - (Q n).profile t) atTop (𝓝 0) := by
    obtain ⟨K,_,hk⟩ := inv
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => hk _ _ _ (h n).small t)
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr ht)).const_mul K
  let β := (CloudLimit.total P)⁻¹
  have hb : 0 < β := inv_pos.mpr p.total_pos
  have hβ : β * CloudLimit.total P = 1 := inv_mul_cancel₀ p.total_pos.ne'
  haveI hp := p.probability hb hβ
  haveI hq := q.probability hb (by rw [← equal_total p q heq]; exact hβ)
  obtain ⟨A,hA,ha⟩ := p.carried β
  obtain ⟨B,hB,hb'⟩ := q.carried β
  exact ⟨law P β,law Q β,hp,hq,p.square_integrable hb,q.square_integrable hb,
    identical_risk p q hb hv,not_congruent p q hb he (fun n => (h n).safe.gap),
    heavy_of_rows p hb ht (fun n => (rows n).1),heavy_of_rows q hb ht (fun n => (rows n).2),
    A,B,hA,hB,ha,hb'⟩

end Placement

lemma Heavy.shift {μ : Measure ℝ} (h : Heavy μ) (c : ℝ) : Heavy (recenter μ c) := by
  intro a b p ha hp hi
  apply h a (b-a*c) p ha hp
  have hj := hi.comp_measurable (f := fun x : ℝ => x - c) (by fun_prop)
  simp only [Function.comp_def] at hj
  convert hj using 1
  funext x
  rw [show a*x+(b-a*c) = a*(x-c)+b by ring]

lemma Heavy.scale {μ : Measure ℝ} (h : Heavy μ) {c : ℝ} (hc : 0 < c) :
    Heavy (dilate μ c) := by
  intro a b p ha hp hi
  apply h (a*c) b p (mul_pos ha hc) hp
  simpa only [Function.comp_def,mul_assoc] using
    (hi.comp_measurable (f := fun x : ℝ => c*x) (by fun_prop))

/-- Integrability of a smoothed high moment would give it at almost every
fixed realization of the independent noise. -/
lemma Heavy.smooth {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Heavy μ) (t : ℝ≥0) :
    Heavy (Heat.smooth μ t) := by
  intro a b p ha hp hi
  change Integrable _ ((μ.prod (gaussianReal 0 t)).map (fun z : ℝ × ℝ => z.1 + z.2)) at hi
  obtain ⟨y,hy⟩ := (hi.comp_measurable (by fun_prop)).prod_left_ae.exists
  apply h a (a*y + b) p ha hp
  simpa only [Function.comp_def,mul_add,add_assoc] using hy

lemma Heavy.moment {μ : Measure ℝ} (h : Heavy μ) {p : ℝ} (hp : 8000 ≤ p) :
    ¬ Integrable (fun x : ℝ => |x| ^ p) μ := by
  simpa using h 1 0 p one_pos hp

theorem heavy_countable_failure :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧ Heavy μ ∧ Heavy ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨d,⟨p⟩⟩ := exists_pattern 1000000 (by norm_num)
  exact Placement.wide_countable
    (Placement.seed_initial (by norm_num) (Placement.seed_estimate 1000000 sector_conversion))
    (Placement.wide_step p.radius (unbounded_synthesis p)
      (Placement.interaction_estimate le_rfl sector_conversion)) inversion

theorem heavy_centered_failure :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∀ s ≥ 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧ Heavy μ ∧ Heavy ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,he,hn,hx,hy,A,B,hA,hB,ha,hb⟩ := heavy_countable_failure
  let a := ∫ x, x ∂μ
  let b := ∫ x, x ∂ν
  obtain ⟨A',hA',ha'⟩ := recenter_carrier hA ha a
  obtain ⟨B',hB',hb'⟩ := recenter_carrier hB hb b
  refine ⟨recenter μ a,recenter ν b,inferInstance,inferInstance,recenter_square hi a,
    recenter_square hj b,recenter_mean hi,recenter_mean hj,?_,mt recenter_pull hn,
    hx.shift a,hy.shift b,
    A',B',hA',hB',ha',hb'⟩
  intro s hs
  rw [recenter_mmse hi,recenter_mmse hj,to_zero hi hj he s hs]

/-- One standardized pair, with the remote-group estimate retained on both sides. -/
theorem heavy_normalized_failure :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ s ≥ 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧ Heavy μ ∧ Heavy ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',he,hn,hx,hy,A,B,hA,hB,ha,hb⟩ := heavy_centered_failure
  have h0 := he 0 le_rfl
  rw [zero_input μ hm,zero_input ν hm'] at h0
  have hp : 0 < ∫ x, x^2 ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg (fun x => sq_nonneg x)) fun h => hn ?_
    refine ⟨0,1,Or.inl rfl,?_⟩
    simp only [zero_add,one_mul,Measure.map_id',zero_mass hi h.symm,zero_mass hj (h.trans h0).symm]
  let a := (√(∫ x, x^2 ∂μ))⁻¹
  have hpa : 0 < a := by unfold a; positivity
  have hu : a^2 * (∫ x, x^2 ∂μ) = 1 := by
    unfold a
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  obtain ⟨A',hA',ha'⟩ := dilate_carrier hA ha a
  obtain ⟨B',hB',hb'⟩ := dilate_carrier hB hb a
  refine ⟨dilate μ a,dilate ν a,inferInstance,inferInstance,dilate_square hi a,
    dilate_square hj a,dilate_mean hm a,dilate_mean hm' a,?_,?_,?_,mt (dilate_pull hpa) hn,
    hx.scale hpa,hy.scale hpa,
    A',B',hA',hB',ha',hb'⟩
  · rw [←zero_input _ (dilate_mean hm a),dilate_mmse hi hpa,mul_zero,zero_input μ hm,hu]
  · rw [←zero_input _ (dilate_mean hm' a),dilate_mmse hj hpa,mul_zero,zero_input ν hm',←h0,hu]
  intro s hs
  rw [dilate_mmse hi hpa,dilate_mmse hj hpa,he _ (mul_nonneg (sq_nonneg a) hs)]

end MMSE.Inverse

namespace Paper
open MMSE MMSE.Inverse MMSE.Heat

/-- Theorem 1 together with the high-moment statement, for the very same pair. -/
def TheoremOneWithTails : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X Y G Z : Ω → ℝ),
    Measurable X ∧ Measurable Y ∧ Measurable G ∧ Measurable Z ∧
    HasLaw G (gaussianReal 0 1) P ∧ HasLaw Z (gaussianReal 0 1) P ∧
    IndepFun (fun ω => (X ω, Y ω)) G P ∧ IndepFun (fun ω => ((X ω, Y ω), G ω)) Z P ∧
    Standard P X ∧ Standard P Y ∧ ¬ Congruent (P.map X) (P.map Y) ∧
    (∃ S T : Set ℝ, S.Countable ∧ T.Countable ∧ P.map X Sᶜ = 0 ∧ P.map Y Tᶜ = 0) ∧
    (∀ p : ℝ, 8000 ≤ p → ¬ Integrable (fun x : ℝ => |x| ^ p) (P.map X) ∧
      ¬ Integrable (fun x : ℝ => |x| ^ p) (P.map Y)) ∧
    (∀ s : ℝ, 0 ≤ s → M P X Z s = M P Y Z s) ∧
    ∀ t : ℝ, 0 < t → t < 1 →
      let U := fun ω => √(1 - t) * X ω + √t * G ω
      let V := fun ω => √(1 - t) * Y ω + √t * G ω
      Standard P U ∧ Standard P V ∧ ¬ Congruent (P.map U) (P.map V) ∧
      (∀ s : ℝ, 0 ≤ s → M P U Z s = M P V Z s) ∧
      ∀ W ∈ ({U, V} : Set (Ω → ℝ)),
        (∀ p : ℝ, 8000 ≤ p → ¬ Integrable (fun x : ℝ => |x| ^ p) (P.map W)) ∧
        (∃ (f : ℝ → ℝ) (F : ℂ → ℂ), P.map W = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
          (∀ x, 0 < f x) ∧ (∀ x, f x ≤ (√(2 * π * t))⁻¹) ∧
          (∀ z, AnalyticAt ℂ F z) ∧ ∀ x : ℝ, F x = (f x : ℂ)) ∧
        (1 / 2 ≤ t → ∀ E : Set ℝ, MeasurableSet E →
          |(P.map W).real E - (gaussianReal 0 1).real E| ≤ 1 - t)

theorem theorem_one_with_tails : TheoremOneWithTails := by
  obtain ⟨μ, ν, hμ, hν, hi, hj, hm, hm', hv, hv', he, hn, HX, HY, S, T, hS, hT, cS, cT⟩ := heavy_normalized_failure
  let γ := gaussianReal 0 1
  let P : Measure (((ℝ × ℝ) × ℝ) × ℝ) := ((μ.prod ν).prod γ).prod γ
  let X := fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.1.1.1
  let Y := fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.1.1.2
  let G := fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.1.2
  let Z := fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.2
  have mX : Measurable X := by fun_prop
  have mY : Measurable Y := by fun_prop
  have mG : Measurable G := by fun_prop
  have mZ : Measurable Z := by fun_prop
  have p₁ : MeasurePreserving (Prod.fst : ((ℝ × ℝ) × ℝ) × ℝ → (ℝ × ℝ) × ℝ) P ((μ.prod ν).prod γ) :=
    measurePreserving_fst
  have p₂ : MeasurePreserving (fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.1.1) P (μ.prod ν) :=
    measurePreserving_fst.comp p₁
  have lX : HasLaw X μ P := ⟨mX.aemeasurable, (measurePreserving_fst.comp p₂).map_eq⟩
  have lY : HasLaw Y ν P := ⟨mY.aemeasurable, (measurePreserving_snd.comp p₂).map_eq⟩
  have lG : HasLaw G γ P := ⟨mG.aemeasurable, (measurePreserving_snd.comp p₁).map_eq⟩
  have lZ : HasLaw Z γ P := ⟨mZ.aemeasurable, measurePreserving_snd.map_eq⟩
  have iZ : IndepFun (fun ω => ((X ω, Y ω), G ω)) Z P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have iG : IndepFun (fun ω => (X ω, Y ω)) G P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    exact p₁.map_eq.trans (congrArg₂ Measure.prod p₂.map_eq.symm lG.map_eq.symm)
  have cX : Channel P X Z μ := ⟨lX, lZ, iZ.comp (φ := fun q : (ℝ × ℝ) × ℝ => q.1.1) (by fun_prop) measurable_id, mX, mZ, hi⟩
  have cY : Channel P Y Z ν := ⟨lY, lZ, iZ.comp (φ := fun q : (ℝ × ℝ) × ℝ => q.1.2) (by fun_prop) measurable_id, mY, mZ, hj⟩
  refine ⟨_, inferInstance, P, inferInstance, X, Y, G, Z, mX, mY, mG, mZ, lG, lZ, iG, iZ,
    standard cX hm hv, standard cY hm' hv', by rw [lX.map_eq, lY.map_eq]; exact hn,
    ⟨S, T, hS, hT, by rw [lX.map_eq]; exact cS, by rw [lY.map_eq]; exact cT⟩,
    (by rw [lX.map_eq, lY.map_eq]; exact fun _ hp => ⟨HX.moment hp, HY.moment hp⟩),
    fun s hs => (cX.formula s).2.trans ((he s hs).trans (cY.formula s).2.symm), ?_⟩
  intro t h₀ h₁ U V
  lift t to ℝ≥0 using h₀.le
  have ht : 0 < t := by exact_mod_cast h₀
  let a := √(1 - (t : ℝ))
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr h₁)
  have hu : a ^ 2 = 1 - (t : ℝ) := Real.sq_sqrt (sub_nonneg.mpr h₁.le)
  have second {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (i : Integrable (fun x : ℝ => x ^ 2) ρ)
      (m : ∫ x, x ∂ρ = 0) (v : ∫ x, x ^ 2 ∂ρ = 1) : ∫ x, x ^ 2 ∂(dilate ρ a) = 1 - t := by
    rw [← zero_input _ (dilate_mean m a), dilate_mmse i ha, mul_zero, zero_input ρ m, v, mul_one, hu]
  have lU : HasLaw U (smooth (dilate μ a) t) P :=
    mixed_law mX mG lX lG (iG.comp measurable_fst measurable_id) t
  have lV : HasLaw V (smooth (dilate ν a) t) P :=
    mixed_law mY mG lY lG (iG.comp measurable_snd measurable_id) t
  have cU : Channel P U Z (smooth (dilate μ a) t) :=
    ⟨lU, lZ, iZ.comp (φ := fun q : (ℝ × ℝ) × ℝ => a * q.1.1 + √(t : ℝ) * q.2) (by fun_prop) measurable_id,
      by fun_prop, mZ, integrable_sq_smooth (dilate_square hi a) t⟩
  have cV : Channel P V Z (smooth (dilate ν a) t) :=
    ⟨lV, lZ, iZ.comp (φ := fun q : (ℝ × ℝ) × ℝ => a * q.1.2 + √(t : ℝ) * q.2) (by fun_prop) measurable_id,
      by fun_prop, mZ, integrable_sq_smooth (dilate_square hj a) t⟩
  refine ⟨standard cU (centered_smooth (dilate_square hi a) (dilate_mean hm a) t)
      (by rw [second_smooth (dilate_square hi a), second hi hm hv, sub_add_cancel]),
    standard cV (centered_smooth (dilate_square hj a) (dilate_mean hm' a) t)
      (by rw [second_smooth (dilate_square hj a), second hj hm' hv', sub_add_cancel]), ?_, ?_, ?_⟩
  · rw [lU.map_eq, lV.map_eq]
    exact fun h => hn (dilate_pull ha (congruent_of_smooth h))
  · intro s hs
    refine (cU.formula s).2.trans (Eq.trans ?_ (cV.formula s).2.symm)
    rw [mmse_smooth (dilate_square hi a) t hs, mmse_smooth (dilate_square hj a) t hs,
      dilate_mmse hi ha, dilate_mmse hj ha, he _ (by positivity)]
  · intro W hW
    rcases (show W = U ∨ W = V by simpa using hW) with rfl | rfl
    · rw [lU.map_eq]
      exact ⟨fun _ hp => ((HX.scale ha).smooth t).moment hp,
        smooth_entire_density (dilate μ a) ht, fun h E hE =>
        close_to_normal (dilate_square hi a) (dilate_mean hm a) (second hi hm hv) h h₁.le E hE⟩
    · rw [lV.map_eq]
      exact ⟨fun _ hp => ((HY.scale ha).smooth t).moment hp,
        smooth_entire_density (dilate ν a) ht, fun h E hE =>
        close_to_normal (dilate_square hj a) (dilate_mean hm' a) (second hj hm' hv') h h₁.le E hE⟩

end Paper

#print axioms MMSE.Inverse.heavy_normalized_failure
#print axioms Paper.theorem_one_with_tails
