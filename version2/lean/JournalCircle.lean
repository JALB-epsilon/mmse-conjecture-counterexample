import ZCDetect

/-! # Lemma 8.1

The library combines the choice of the circle with the pole test in `Low.detect_circle`. Here the
statement about the circle is separate. The proof is the first part of the proof in the library. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology Real
namespace MMSE.Low
namespace Model
variable (A : Model)

/-- The first coordinate of `P_A(-t, z)` and of its reflection for `t ≥ 0`, and the functions `E`
and `E(-·)`, do not vanish at `z`. -/
def Nonzero (z : ℂ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → A.moment 0 (-(t : ℂ)) z ≠ 0 ∧ A.moment 0 (-(t : ℂ)) (-z) ≠ 0) ∧
    A.edge z 0 ≠ 0 ∧ A.mirror.edge z 0 ≠ 0

/-- The weights of the reflected law give the first coordinate at the reflected point. -/
theorem reflected_moment (s z : ℂ) : A.mirror.moment 0 s z = A.moment 0 s (-z) := by
  simp only [moment, mirror, tilt, pow_zero, mul_one]
  rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [neg_neg]
  congr 2
  push_cast
  ring

private lemma ends_ne : -A.R ≠ A.R := by linarith [A.pos]

private lemma pair_mem (x : ℝ) (hx : x ∈ ({-A.R, A.R} : Finset ℝ)) : x ∈ A.S := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact A.left
  · exact A.right

private def endpoints : Model where
  S := {-A.R, A.R}
  p x := if x ∈ ({-A.R, A.R} : Finset ℝ) then A.p x / (A.p (-A.R) + A.p A.R) else 0
  R := A.R
  pos := A.pos
  left := by simp
  right := by simp
  bound := fun x hx => A.bound x (A.pair_mem x hx)
  mass_pos := by
    intro x hx
    rw [if_pos hx]
    exact div_pos (A.mass_pos x (A.pair_mem x hx))
      (add_pos (A.mass_pos _ A.left) (A.mass_pos _ A.right))
  outside := fun _ hx => if_neg hx
  total := by
    rw [Finset.sum_pair A.ends_ne]
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, if_true]
    rw [← add_div, div_self (add_pos (A.mass_pos _ A.left) (A.mass_pos _ A.right)).ne']

private lemma endpoints_moment (z : ℂ) :
    A.endpoints.moment 0 0 z = A.edge z 0 / ((A.p (-A.R) + A.p A.R : ℝ) : ℂ) := by
  simp only [moment, endpoints, Finset.sum_pair A.ends_ne, tilt, edge,
    Finset.mem_insert, Finset.mem_singleton, true_or, or_true, if_true, Complex.ofReal_div]
  ring

private lemma edge_mirror_eq (z : ℂ) : A.mirror.edge z 0 = A.edge (-z) 0 := by
  simp only [edge, tilt, mirror_p, mirror_R, neg_neg, Complex.ofReal_neg, pow_zero, mul_one,
    zero_mul, zero_div, sub_zero, neg_mul, mul_neg, add_comm]

private lemma clear_strip : ∃ M : ℝ, ∀ z : ℂ,
    M < |z.re| ∨ (∀ x ∈ A.S, 0 < Real.cos (x * z.im)) → A.Nonzero z := by
  obtain ⟨M, hM⟩ := A.outer
  obtain ⟨K, hK⟩ := A.endpoints.outer
  refine ⟨max M K, fun z hz => ?_⟩
  constructor
  · intro t ht
    rcases hz with h | h
    · exact hM z ((le_max_left M K).trans_lt h) t ht
    · exact A.bright h t
  have h : A.endpoints.moment 0 (-(↑(0 : ℝ))) z ≠ 0 ∧
      A.endpoints.moment 0 (-(↑(0 : ℝ))) (-z) ≠ 0 := by
    rcases hz with h | h
    · exact hK z ((le_max_right M K).trans_lt h) 0 le_rfl
    · exact A.endpoints.bright (fun x hx => h x (A.pair_mem x hx)) 0
  simp only [Complex.ofReal_zero, neg_zero, endpoints_moment] at h
  rw [A.edge_mirror_eq]
  exact ⟨fun e => h.1 (by rw [e, zero_div]), fun e => h.2 (by rw [e, zero_div])⟩

private lemma root_im_pos : 0 < A.root.im := by
  rw [root, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  exact div_pos Real.pi_pos (mul_pos two_pos A.pos)

private lemma analytic_moment (k : ℕ) (s z : ℂ) :
    AnalyticAt ℂ (Function.uncurry (A.moment k)) (s, z) := by
  simp only [Function.uncurry_def, moment, tilt]
  refine Finset.analyticAt_fun_sum _ ?_
  intro x _
  have h : AnalyticAt ℂ
      (fun u : ℂ × ℂ => (x : ℂ) * u.2 - u.1 * (x : ℂ)^2 / 2) (s, z) :=
    (analyticAt_const.mul analyticAt_snd).sub (analyticAt_fst.mul analyticAt_const).div_const
  exact (analyticAt_const.mul h.cexp).mul analyticAt_const

private lemma analytic_cost {s z : ℂ} (h : A.moment 0 s z ≠ 0) :
    AnalyticAt ℂ (Function.uncurry A.cost) (s, z) :=
  (A.analytic_moment 2 s z).sub
    (((A.analytic_moment 1 s z).pow 2).div (A.analytic_moment 0 s z) h)

private lemma analytic_sym {z : ℂ} (h : A.Nonzero z) {t : ℝ} (ht : 0 ≤ t) :
    AnalyticAt ℂ (Function.uncurry A.sym) (-(t : ℂ), z) := by
  obtain ⟨hp, hn⟩ := h.1 t ht
  exact (A.analytic_cost hp).add
    ((A.analytic_cost hn).comp (f := fun p : ℂ × ℂ => (p.1, -p.2))
      (x := (-(t : ℂ), z)) (analyticAt_fst.prod analyticAt_snd.neg))

end Model

private lemma analytic_error {A B : Model} {z : ℂ} (h : A.Nonzero z ∧ B.Nonzero z)
    {t : ℝ} (ht : 0 ≤ t) :
    AnalyticAt ℂ (Function.uncurry (error A B)) (-(t : ℂ), z) :=
  (A.analytic_sym h.1 ht).sub (B.analytic_sym h.2 ht)

private lemma error_even (A B : Model) (s z : ℂ) : error A B s (-z) = error A B s z := by
  simp only [error, Model.sym, neg_neg, add_comm]

private lemma joined_circle {F : ℂ → ℂ → ℂ} {c v : ℂ} {R : ℝ}
    (hv : v ∈ sphere c R)
    (ha : ∀ z ∈ segment ℝ (0 : ℂ) v ∪ sphere c R,
      AnalyticAt ℂ (Function.uncurry F) (0, z)) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ 0 ∈ U ∧
      (∀ z ∈ U, AnalyticAt ℂ (Function.uncurry F) (0, z)) ∧ sphere c R ⊆ U := by
  let G := {z : ℂ | AnalyticAt ℂ (Function.uncurry F) (0, z)}
  have ho : IsOpen G :=
    (isOpen_analyticAt ℂ (Function.uncurry F)).preimage
      (show Continuous (fun z : ℂ => ((0 : ℂ), z)) from continuous_const.prodMk continuous_id)
  let V := segment ℝ (0 : ℂ) v ∪ sphere c R
  have h₀ : (0 : ℂ) ∈ V := Or.inl (left_mem_segment _ _ _)
  have hdim : 1 < Module.rank ℝ ℂ := by
    erw [Complex.rank_real_complex]
    norm_num
  have hV : IsPreconnected V := IsPreconnected.union v (right_mem_segment _ _ _) hv
    (convex_segment _ _).isPreconnected (isPreconnected_sphere hdim c R)
  have hsub : V ⊆ G := fun z hz => ha z hz
  refine ⟨connectedComponentIn G 0, ho.connectedComponentIn, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn (hsub h₀), fun _ hz => connectedComponentIn_subset G 0 hz, ?_⟩
  exact subset_union_right.trans (hV.subset_connectedComponentIn h₀ hsub)

/-- Lemma 8.1. The circle has center `c` and radius `R`, and `w` is `A.root`. The contour integrals
vanish for all sufficiently small complex `s ≠ 0`, and `F` is jointly holomorphic at `(-t, z)` for
`t ≥ 0` and `z` on the circle. -/
theorem exists_circle {l : Filter ℝ} [l.NeBot] {A B : Model}
    (hl : l ≤ 𝓝[>] 0) (hf : Flat l (error A B)) :
    ∃ (c : ℂ) (R : ℝ), 0 < R ∧ A.root ∈ ball c R ∧ -A.root ∉ closedBall c R ∧
      (∀ z ∈ sphere c R, A.Nonzero z ∧ B.Nonzero z) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z ∈ sphere c R,
        AnalyticAt ℂ (Function.uncurry (error A B)) (-(t : ℂ), z)) ∧
      ∃ δ > 0, ∀ s : ℂ, ‖s‖ ≤ δ → s ≠ 0 → Vanish (error A B) s c R := by
  obtain ⟨m, hm⟩ := A.clear_strip
  obtain ⟨n, hn⟩ := B.clear_strip
  have hw : ∀ w ∈ ({A.root} : Finset ℂ), 0 < w.im := by
    simpa only [Finset.mem_singleton, forall_eq] using A.root_im_pos
  obtain ⟨c, R, hR, hroot, hc, v, hv, hseg⟩ :=
    big_circle (A.S ∪ B.S) {A.root} hw (max m n)
  have clear (z : ℂ) (hz : z ∈ segment ℝ (0 : ℂ) v ∪ sphere c R) : A.Nonzero z ∧ B.Nonzero z := by
    rcases lt_or_ge (max m n) |z.re| with h | h
    · exact ⟨hm z (Or.inl ((le_max_left m n).trans_lt h)),
        hn z (Or.inl ((le_max_right m n).trans_lt h))⟩
    have hp : ∀ x ∈ A.S ∪ B.S, 0 < Real.cos (x * z.im) :=
      hz.elim (hseg z) (fun hz' => hc z hz' h)
    exact ⟨hm z (Or.inr (fun x hx => hp x (Finset.mem_union_left _ hx))),
      hn z (Or.inr (fun x hx => hp x (Finset.mem_union_right _ hx)))⟩
  have hzero : ∀ z ∈ segment ℝ (0 : ℂ) v ∪ sphere c R,
      AnalyticAt ℂ (Function.uncurry (error A B)) (0, z) := by
    intro z hz
    simpa only [Complex.ofReal_zero, neg_zero] using analytic_error (clear z hz) (t := 0) le_rfl
  obtain ⟨U, ho, hu, h₀, ha, hU⟩ := joined_circle hv hzero
  have H : Primitive.Region (error A B) U := ⟨ho, h₀, ha⟩
  obtain ⟨hw₁, hw₂⟩ := hroot A.root (Finset.mem_singleton_self _)
  exact ⟨c, R, hR, hw₁, hw₂, fun z hz => clear z (Or.inr hz),
    fun t ht z hz => analytic_error (clear z (Or.inr hz)) ht,
    H.small_periods hl hf (error_even A B) hu hR hU⟩

#print axioms exists_circle
#print axioms Model.reflected_moment
end MMSE.Low
