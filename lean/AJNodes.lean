import AKSolution

/-! # Interlacing of the three Jacobi sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


/-- Monic second-degree characteristic polynomial of the leading block. -/
def Triple.quad (p : Triple ℝ) (x : ℝ) := x^2-p.a*x-1

/-- Characteristic polynomial of the three-site Jacobi matrix. -/
def Triple.cubic (p : Triple ℝ) (x : ℝ) := (x-p.c)*p.quad x - p.b*x

structure Spectrum (p : Triple ℝ) where
  positive : 0 < p.b
  site : Fin 3 → ℝ
  distinct : Function.Injective site
  root : ∀ i, p.cubic (site i) = 0

namespace Triple

variable {p : Triple ℝ}

lemma far (hb : 0 < p.b) : ∃ r > 0, 0 < p.quad (-r) ∧ 0 < p.quad r ∧
    p.cubic (-r) < 0 ∧ 0 < p.cubic r := by
  let r := |p.a| + |p.c| + p.b + 3
  have hr : 1 < r := by unfold r; linarith [abs_nonneg p.a,abs_nonneg p.c]
  have hr' : 0 < r := zero_lt_one.trans hr
  have h₁ : p.a+p.b+2 ≤ r := by
    unfold r
    linarith [le_abs_self p.a,abs_nonneg p.c]
  have h₂ : -p.a+p.b+2 ≤ r := by
    unfold r
    linarith [neg_le_abs p.a,abs_nonneg p.c]
  have h₃ : 1 ≤ r-p.c := by
    unfold r
    linarith [le_abs_self p.c,abs_nonneg p.a]
  have h₄ : 1 ≤ r+p.c := by
    unfold r
    linarith [neg_le_abs p.c,abs_nonneg p.a]
  have hp : p.b*r < p.quad r := by
    unfold quad
    nlinarith only [hr,mul_le_mul_of_nonneg_right h₁ hr'.le]
  have hn : p.b*r < p.quad (-r) := by
    unfold quad
    nlinarith only [hr,mul_le_mul_of_nonneg_right h₂ hr'.le]
  have hn' := (mul_pos hb hr').trans hn
  have hp' := (mul_pos hb hr').trans hp
  refine ⟨r,hr',hn',hp',?_,?_⟩
  · unfold cubic
    nlinarith only [hn,mul_le_mul_of_nonneg_right h₄ hn'.le]
  unfold cubic
  nlinarith only [hp,mul_le_mul_of_nonneg_right h₃ hp'.le]

lemma spectrum (hb : 0 < p.b) : Nonempty (Spectrum p) := by
  obtain ⟨r,hr,hqn,hqp,hcn,hcp⟩ := far hb
  have hq : Continuous p.quad := by unfold quad; fun_prop
  have hc : Continuous p.cubic := by unfold cubic; fun_prop
  have hz : p.quad 0 < 0 := by simp [quad]
  obtain ⟨u,⟨hu,hu'⟩,eu⟩ := intermediate_value_Ioo' (neg_nonpos.mpr hr.le)
    hq.continuousOn (show 0 ∈ Ioo (p.quad 0) (p.quad (-r)) from ⟨hz,hqn⟩)
  obtain ⟨v,⟨hv,hv'⟩,ev⟩ := intermediate_value_Ioo hr.le
    hq.continuousOn (show 0 ∈ Ioo (p.quad 0) (p.quad r) from ⟨hz,hqp⟩)
  have hl : 0 < p.cubic u := by
    rw [cubic,eu,mul_zero,zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hb hu')
  have hh : p.cubic v < 0 := by
    rw [cubic,ev,mul_zero,zero_sub]
    exact neg_neg_of_pos (mul_pos hb hv)
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo hu.le hc.continuousOn
    (show 0 ∈ Ioo (p.cubic (-r)) (p.cubic u) from ⟨hcn,hl⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo' (hu'.trans hv).le hc.continuousOn
    (show 0 ∈ Ioo (p.cubic v) (p.cubic u) from ⟨hh,hl⟩)
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo hv'.le hc.continuousOn
    (show 0 ∈ Ioo (p.cubic v) (p.cubic r) from ⟨hh,hcp⟩)
  have hxy : x < y := hx.2.trans hy.1
  have hyz : y < z := hy.2.trans hz.1
  refine ⟨⟨hb,![x,y,z],?_,?_⟩⟩
  · apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hxy
    exact hyz
  intro i
  fin_cases i
  · exact ex
  · exact ey
  exact ez

end Triple


end Three

end MMSE
