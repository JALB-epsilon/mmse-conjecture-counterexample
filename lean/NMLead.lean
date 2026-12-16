import NMComparison

/-! # Dominance at the two ends of the observation axis -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Mix
open Component

variable {n : ℕ} (A : Mix n) {a d : ℝ} {s z : ℂ}

def envelope (s z : ℂ) := ∑ i, ‖A.atom s z i‖

lemma envelope_pos (s z : ℂ) : 0 < A.envelope s z := by
  haveI := A.nonempty
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  exact norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr (A.pos i).ne')
    (Complex.exp_ne_zero _))

structure Leading (d : ℝ) (k : Fin n) : Prop where
  variance : ∀ i, A.b i ≤ A.b k
  site : ∀ i, A.b i = A.b k → d * A.x i ≤ d * A.x k

lemma leading (d : ℝ) : ∃ k, A.Leading d k := by
  haveI := A.nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ A.b Finset.univ_nonempty
  let S := Finset.univ.filter fun i => A.b i = A.b j
  have hs : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  obtain ⟨k,hk,hl⟩ := Finset.exists_max_image S (fun i => d*A.x i) hs
  have he := (Finset.mem_filter.mp hk).2
  refine ⟨k,fun i => (hj i (Finset.mem_univ _)).trans_eq he.symm,?_⟩
  exact fun i hi => hl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans he⟩)

private lemma ratio_bound (ha : 0 ≤ a) (hd : d^2 = 1)
    {k : Fin n} (hk : A.Leading d k) (i : Fin n) :
    ∀ᶠ p in Component.tail a,
      part (A.b i) (A.x i) p.1 (↑(d*p.2:ℝ)) / part (A.b k) (A.x k) p.1 (↑(d*p.2:ℝ)) = 1 ∨
      ‖part (A.b i) (A.x i) p.1 (↑(d*p.2:ℝ)) / part (A.b k) (A.x k) p.1 (↑(d*p.2:ℝ))‖
        ≤ A.w k/4 := by
  by_cases he : A.b i = A.b k ∧ A.x i = A.x k
  · exact Eventually.of_forall fun p => Or.inl (by
      rw [he.1,he.2]; exact div_self (Complex.exp_ne_zero _))
  have hp : 0 < A.w k/4 := div_pos (A.pos k) (by norm_num)
  have hs : ∀ᶠ p in Component.tail a,
      (phase (A.b i) (A.x i) p.1 (↑(d*p.2:ℝ))).re -
      (phase (A.b k) (A.x k) p.1 (↑(d*p.2:ℝ))).re < Real.log (A.w k/4) := by
    rcases (hk.variance i).eq_or_lt with hb|hb
    · have h₁ : d*A.x i < d*A.x k := lt_of_le_of_ne (hk.site i hb)
        (fun h => he ⟨hb,mul_left_cancel₀ (by intro hz; simp [hz] at hd) h⟩)
      rw [hb]; exact linear_small ha _ h₁ _
    exact quadratic_small ha hb _ _ d _ hd
  filter_upwards [hs] with p hp'
  right
  rw [part,part,norm_div,Complex.norm_exp,Complex.norm_exp,← Real.exp_sub]
  exact (Real.exp_le_exp.mpr hp'.le).trans_eq (Real.exp_log hp)

private lemma sum_lower (g : Fin n → ℂ) (k : Fin n) (hk : g k = 1)
    (h : ∀ i, g i = 1 ∨ ‖g i‖ ≤ A.w k/4) :
    (∑ i, ‖(A.w i:ℂ)*g i‖) ≤ 2 * ‖∑ i, (A.w i:ℂ)*g i‖ := by
  have ht (i : Fin n) : ‖(A.w i:ℂ)*g i‖ ≤ ((A.w i:ℂ)*g i).re + A.w i * (A.w k / 2) := by
    have hp := A.pos i
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rcases h i with he|hb
    · rw [he,norm_one,Complex.one_re]; linarith [A.pos k]
    linarith [Complex.abs_re_le_norm (g i),neg_le_abs (g i).re]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
  rw [Finset.sum_add_distrib,← Complex.re_sum,← Finset.sum_mul,A.total,one_mul] at hs
  have hl : A.w k ≤ ∑ i, ‖(A.w i:ℂ)*g i‖ := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ k))
    rw [hk,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
  linarith [Complex.re_le_norm (∑ i, (A.w i:ℂ)*g i)]

lemma tail_lower (ha : 0 ≤ a) (hd : d^2 = 1) :
    ∀ᶠ p in Component.tail a, A.envelope p.1 (↑(d*p.2:ℝ)) ≤ 2 * ‖A.likelihood p.1 (↑(d*p.2:ℝ))‖ := by
  obtain ⟨k,hk⟩ := A.leading d
  filter_upwards [eventually_all.mpr (fun i => A.ratio_bound ha hd hk i)] with p hp
  let R := fun i => part (A.b i) (A.x i) p.1 (↑(d*p.2:ℝ))
  have hn : R k ≠ 0 := Complex.exp_ne_zero _
  have h := A.sum_lower (fun i => R i/R k) k (div_self hn) hp
  rw [← div_le_div_iff_of_pos_right (norm_pos_iff.mpr hn),mul_div_assoc,← norm_div,
    envelope,likelihood,Finset.sum_div,Finset.sum_div]
  simp only [atom]
  simp only [← mul_div_assoc,norm_div] at h
  exact h

end MMSE.SamplingLaw.Mix
