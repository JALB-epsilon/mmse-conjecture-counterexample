import NMPosterior
import NMLead

/-! # A common zero-free neighborhood for all real observations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Mix
open Component

variable {n : ℕ} (A : Mix n) {a d : ℝ}

lemma real_envelope (ha : 0 ≤ a) (z : ℝ) :
    A.envelope a z = (A.likelihood a z).re := by
  rw [envelope,likelihood,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hp,hi⟩ := part_real_pos ha (A.b i) (A.x i) z
  have h₁ : 0 < (A.atom a z i).re := by
    rw [atom,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos (A.pos i) hp
  have h₂ : (A.atom a z i).im = 0 := by
    rw [atom,Complex.mul_im,Complex.ofReal_im,hi,mul_zero,zero_mul,zero_add]
  have he : (((A.atom a z i).re:ℝ):ℂ) = A.atom a z i :=
    Complex.ext rfl (by rw [Complex.ofReal_im,h₂])
  exact (congrArg norm he.symm).trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₁])

lemma atom_cont (ha : 0 ≤ a) (z : ℝ) (i : Fin n) :
    ContinuousAt (fun p : ℂ × ℝ => A.atom p.1 p.2 i) ((a:ℂ),z) := by
  have hp := (part_analytic (den_pos (A.b i) ha) (A.x i) (z:ℂ)).continuousAt
  exact continuousAt_const.mul (hp.comp (x:=((a:ℂ),z))
    (f:=fun p : ℂ × ℝ => (p.1,(p.2:ℂ))) (by fun_prop))

lemma lower_local (ha : 0 ≤ a) (z : ℝ) :
    ∀ᶠ p : ℂ × ℝ in 𝓝 ((a:ℂ),z), A.envelope p.1 p.2 < 2 * ‖A.likelihood p.1 p.2‖ := by
  have h₁ : ContinuousAt (fun p : ℂ × ℝ => A.envelope p.1 p.2) ((a:ℂ),z) :=
    tendsto_finset_sum Finset.univ fun i _ => (A.atom_cont ha z i).norm.tendsto
  have h₂ : ContinuousAt (fun p : ℂ × ℝ => A.likelihood p.1 p.2) ((a:ℂ),z) :=
    tendsto_finset_sum Finset.univ fun i _ => (A.atom_cont ha z i).tendsto
  apply h₁.eventually_lt (continuousAt_const.mul h₂.norm)
  change A.envelope a z < 2*‖A.likelihood a z‖
  linarith [A.real_envelope ha z,A.envelope_pos a z,Complex.re_le_norm (A.likelihood a z)]

lemma lower_compact (ha : 0 ≤ a) (R : ℝ) :
    ∀ᶠ s in 𝓝 (a:ℂ), ∀ z ∈ Icc (-R) R, A.envelope s z ≤ 2*‖A.likelihood s z‖ := by
  let S : Set (ℂ × ℝ) := {p | A.envelope p.1 p.2 < 2*‖A.likelihood p.1 p.2‖}
  have hi : ({(a:ℂ)} : Set ℂ) ×ˢ Icc (-R) R ⊆ interior S := by
    rintro ⟨s,z⟩ ⟨hs,_⟩
    have he : s = (a:ℂ) := hs
    subst s
    exact mem_interior_iff_mem_nhds.mpr (A.lower_local ha z)
  obtain ⟨U,V,hu,_,ho,hv,hs⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hi
  filter_upwards [hu.eventually_mem (ho (mem_singleton (a:ℂ)))] with s hs' z hz
  have ht : (s,z) ∈ S := interior_subset (hs ⟨hs',hv hz⟩)
  exact le_of_lt ht

lemma lower_end (ha : 0 ≤ a) (hd : d^2 = 1) :
    ∃ R : ℝ, ∀ᶠ s in 𝓝 (a:ℂ), ∀ z ≥ R, A.envelope s (↑(d*z:ℝ)) ≤
      2 * ‖A.likelihood s (↑(d*z:ℝ))‖ := by
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp (A.tail_lower ha hd)
  obtain ⟨R,hR⟩ := eventually_atTop.1 hQ
  exact ⟨R,hP.mono fun _ hs z hz => h hs (hR z hz)⟩

theorem lower_all (ha : 0 ≤ a) :
    ∀ᶠ s in 𝓝 (a:ℂ), ∀ z : ℝ, A.envelope s z ≤ 2*‖A.likelihood s z‖ := by
  obtain ⟨R,hr⟩ := A.lower_end ha (d:=1) (by norm_num)
  obtain ⟨L,hl⟩ := A.lower_end ha (d:=-1) (by norm_num)
  filter_upwards [hr,hl,A.lower_compact ha (max L R)] with s hs ht hu z
  rcases le_total R z with hi|hi
  · simpa only [one_mul] using hs z hi
  rcases le_total L (-z) with hj|hj
  · simpa only [neg_one_mul,neg_neg] using ht (-z) hj
  exact hu z ⟨by linarith [le_max_left L R],hi.trans (le_max_right _ _)⟩

lemma likelihood_ne {s z : ℂ} (h : A.envelope s z ≤ 2*‖A.likelihood s z‖) :
    A.likelihood s z ≠ 0 := by
  intro he
  rw [he,norm_zero,mul_zero] at h
  exact (A.envelope_pos s z).not_ge h

end MMSE.SamplingLaw.Mix
