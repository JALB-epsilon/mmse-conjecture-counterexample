import UAWindow

/-! # Effect of omitting the outer sites on posterior means -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Pattern

variable (p : Pattern k d)

/-- A comparison that is unchanged when both clouds receive the same new atom. -/
def DropOuter (P Q : Cloud) : Prop :=
  ∀ f : ℝ → ℂ, (∑ u ∈ P.S, (P.w u : ℂ) * f u) - (∑ u ∈ Q.S, (Q.w u : ℂ) * f u) =
    ∑ u ∈ p.base.S \ unitSites, (p.base.w u : ℂ) * f u

lemma drop_outer : p.DropOuter p.base p.core := by
  intro f
  rw [Finset.sum_sdiff_eq_sub p.unit_subset]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [p.core_weight hu]

lemma drop_outer_plus (N : ℝ) :
    p.DropOuter (p.base.addOrigin (p.tiny_pos N)) (p.corePlus N) := by
  intro f
  rw [corePlus, Cloud.addOrigin_sum p.no_origin, Cloud.addOrigin_sum p.no_origin_core,
    add_sub_add_left_eq_sub]
  exact p.drop_outer f

private lemma drop_mean (h : p.DropOuter P Q) (hP : P.Guarded L s) (hQ : Q.Guarded L s)
    (y : ℝ) :
    (P.m s y - Q.m s y) * P.D s y =
      ∑ u ∈ p.base.S \ unitSites, (p.base.w u : ℂ) * (ek s y u * ((u : ℂ) - Q.m s y)) := by
  rw [← h]
  simp only [← mul_assoc, hQ.centered, sub_zero]
  rw [sub_mul, Cloud.m, div_mul_cancel₀ _ (hP.D_ne y), mul_comm (Q.m _ _)]
  simp only [Cloud.N, Cloud.D, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]

private lemma drop_bound (y : ℝ) (hp : 0 < s.re) (hy : |y| ≤ 3/2)
    (z : ℂ) (hz : ‖z‖ ≤ L*d) :
    ‖∑ u ∈ p.base.S \ unitSites, (p.base.w u : ℂ) * (ek s y u * ((u : ℂ)-z))‖ ≤
      Real.exp (s.re*(|y|-3/2)) * gk s.re y (side y) * (d+L*d) := by
  let c := Real.exp (s.re*(|y|-3/2)) * gk s.re y (side y) * (d+L*d)
  calc
    _ ≤ ∑ u ∈ p.base.S \ unitSites, p.base.w u * c := by
      refine norm_sum_le_of_le _ fun u hu => ?_
      obtain ⟨hu, hno⟩ := Finset.mem_sdiff.mp hu
      have ho : 2 ≤ |u| := by
        rcases p.outside u hu with h|h|h
        · exact (hno (by simp [h, unitSites])).elim
        · exact (hno (by simp [h, unitSites])).elim
        exact h
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.base.pos u hu).le,
        norm_mul, ek_norm]
      have hn : ‖(u : ℂ) - z‖ ≤ d+L*d :=
        (norm_sub_le _ _).trans (add_le_add (by simpa using p.bound u hu) hz)
      have hh := gk_pos s.re y (side y)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (side_outer hp.le hy ho) hn
        (norm_nonneg _) (by positivity)) (p.base.pos u hu).le
    _ ≤ ∑ u ∈ p.base.S, p.base.w u * c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      intro u hu _
      have hd := p.radius
      have hld := (norm_nonneg z).trans hz
      have hg := gk_pos s.re y (side y)
      unfold c
      exact mul_nonneg (p.base.pos u hu).le
        (mul_nonneg (by positivity) (by linarith))
    _ = _ := by rw [← Finset.sum_mul, ← Cloud.total, p.unit, one_mul]


def displacementCost (L : ℝ) := 2*(L*d) + L*(d+L*d)/p.base.w 1

lemma displacementCost_nonneg (hl : 0 ≤ L) : 0 ≤ p.displacementCost L := by
  have hw := p.base.pos 1 p.pos
  have hd : 0 < d := by linarith [p.radius]
  unfold displacementCost
  positivity

private lemma drop_m (h : p.DropOuter P Q) (hP : P.Guarded L s) (hQ : Q.Guarded L s)
    (hL : 0 ≤ L) (hp : 0 < s.re) (y : ℝ) (h₁ : ‖P.m s y‖ ≤ L*d)
    (h₂ : ‖Q.m s y‖ ≤ L*d) (h₃ : p.base.Dpos s.re y ≤ P.Dpos s.re y) :
    ‖P.m s y - Q.m s y‖ ≤ p.displacementCost L * Real.exp (s.re*(|y|-3/2)) := by
  have hw := p.base.pos 1 p.pos
  have hd : 0 < d := by linarith [p.radius]
  rcases le_total |y| (3/2) with hy|hy
  · have hh : p.base.w 1 * gk s.re y (side y) ≤ L * ‖P.D s y‖ :=
      (p.side_base s.re y).trans (h₃.trans (hP y))
    rw [displacementCost, ← mul_le_mul_iff_left₀ (norm_pos_iff.mpr (hP.D_ne y)),
      ← norm_mul, p.drop_mean h hP hQ]
    refine (p.drop_bound y hp hy _ h₂).trans ?_
    calc
      _ = (p.base.w 1 * gk s.re y (side y)) *
          ((d+L*d)/p.base.w 1 * Real.exp (s.re*(|y|-3/2))) := by field_simp
      _ ≤ (L * ‖P.D s y‖) * ((d+L*d)/p.base.w 1 * Real.exp (s.re*(|y|-3/2))) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = L*(d+L*d)/p.base.w 1 * Real.exp (s.re*(|y|-3/2)) * ‖P.D s y‖ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← two_mul]
    refine le_trans ?_ (le_mul_of_one_le_right (p.displacementCost_nonneg hL)
      (Real.one_le_exp_iff.mpr (mul_nonneg hp.le (sub_nonneg.mpr hy))))
    exact le_add_of_nonneg_right (by positivity)

lemma drop_product (hg : p.BlockGuard N L s) (hL : 0 ≤ L) (hp : 0 < s.re) (y : ℝ) :
    ‖p.base.m s y * (p.base.addOrigin (p.tiny_pos N)).m s y -
      p.core.m s y * (p.corePlus N).m s y‖ ≤
      2*(L*d)*p.displacementCost L * Real.exp (s.re*(|y|-3/2)) := by
  have hd : 0 ≤ d := by linarith [p.radius]
  have ha := hg.base.m_support hd p.bound y
  have hb := hg.core.m_support hd p.core_bound y
  have hc := hg.full.m_support hd (Cloud.support_addOrigin _ hd p.bound) y
  have he := hg.middle.m_support hd (p.corePlus_bound N) y
  have h₁ := p.drop_m p.drop_outer hg.base hg.core hL hp y ha hb le_rfl
  have h₃ : p.base.Dpos s.re y ≤ (p.base.addOrigin (p.tiny_pos N)).Dpos s.re y := by
    rw [Cloud.Dpos_addOrigin p.no_origin]
    exact le_add_of_nonneg_left (mul_nonneg (p.tiny_pos _).le (gk_pos _ _ _).le)
  have h₂ := p.drop_m (p.drop_outer_plus N) hg.full hg.middle hL hp y hc he h₃
  generalize p.base.m s y = a at *
  generalize p.core.m s y = b at *
  generalize (p.base.addOrigin (p.tiny_pos N)).m s y = c at *
  generalize (p.corePlus N).m s y = e at *
  rw [show a*c - b*e = (a-b)*c + b*(c-e) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul h₁ hc (norm_nonneg _) ((norm_nonneg _).trans h₁))
    (mul_le_mul hb h₂ (norm_nonneg _) ((norm_nonneg _).trans hb))).trans_eq (by ring)


private lemma risk_drop (hg : p.BlockGuard N L s) (hL : 0 ≤ L) (hp : 0 < s.re) (y : ℝ) :
    ‖((p.base.addOrigin (p.tiny_pos N)).R s y - p.base.R s y) -
      ((p.corePlus N).R s y - p.core.R s y)‖ ≤
      tiny p.base N * (2*(L*d)*p.displacementCost L) * Real.exp (-s.re) *
      (gk s.re y 1 + gk s.re y (-1)) := by
  have he : gk s.re y (side y) ≤ gk s.re y 1 + gk s.re y (-1) := by
    unfold side
    split
    · exact le_add_of_nonneg_right (gk_pos _ _ _).le
    · exact le_add_of_nonneg_left (gk_pos _ _ _).le
  have hd : 0 ≤ d := by linarith [p.radius]
  have hq := p.tiny_pos N
  have hc := p.displacementCost_nonneg hL
  have hx := p.drop_product hg hL hp y
  unfold corePlus at hx ⊢
  rw [Cloud.R_addOrigin p.no_origin hg.base hg.full,
    Cloud.R_addOrigin p.no_origin_core hg.core hg.middle, ← mul_sub,
    mul_assoc (ek _ _ _), mul_assoc (ek _ _ _), ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hq.le, norm_mul, ek_norm]
  calc
    _ ≤ tiny p.base N * (gk s.re y 0 *
        (2*(L*d)*p.displacementCost L * Real.exp (s.re*(|y|-3/2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (gk_pos _ _ _).le) hq.le
    _ = tiny p.base N * (2*(L*d)*p.displacementCost L) *
        (gk s.re y 0 * Real.exp (s.re*(|y|-3/2))) := by ring
    _ ≤ _ := by rw [side_weight, ← mul_assoc]; gcongr

def gainCost (L : ℝ) := 4 * (2*(L*d)*p.displacementCost L)

lemma gainCost_nonneg (hl : 0 ≤ L) : 0 ≤ p.gainCost L := by
  have hd : 0 ≤ d := by linarith [p.radius]
  have hc := p.displacementCost_nonneg hl
  unfold gainCost
  positivity

/-- The outer sites induce exponentially small error in the response to the
central insertion. The exponent is independent of the denominator constant. -/
theorem insert_mid_error (hg : p.BlockGuard N L s) (hL : 0 ≤ L)
    (hp : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re) :
    ‖p.insertGain N s - p.midGain N s‖ ≤
      p.gainCost L * tiny p.base N * ‖s‖ * Real.exp (-s.re) := by
  let b := 2*(L*d)*p.displacementCost L
  let f := fun y => ((p.base.addOrigin (p.tiny_pos N)).R s y - p.base.R s y) -
    ((p.corePlus N).R s y - p.core.R s y)
  have hi := norm_integral_le_of_norm_le (f := f)
    (((gk_integrable hp 1).add (gk_integrable hp (-1))).const_mul
      (tiny p.base N * b * Real.exp (-s.re))) (ae_of_all _ (p.risk_drop hg hL hp))
  erw [integral_const_mul, integral_add (gk_integrable hp 1) (gk_integrable hp (-1)),
    gk_integral hp, gk_integral hp] at hi
  have hq := p.tiny_pos N
  have hd : 0 ≤ d := by linarith [p.radius]
  have hc := p.displacementCost_nonneg hL
  have hb : 0 ≤ b := by unfold b; positivity
  have hrt : √‖s‖/√s.re ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hp), Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hp.le]⟩
  have h₁ := hg.full.R_integrable hp
  have h₂ := hg.base.R_integrable hp
  have h₃ := hg.middle.R_integrable hp
  have h₄ := hg.core.R_integrable hp
  erw [insertGain, midGain, Cloud.B, Cloud.B, Cloud.B, Cloud.B, ← mul_sub,
    ← mul_sub, ← mul_sub, ← integral_sub h₁ h₂, ← integral_sub h₃ h₄,
    ← integral_sub (h₁.sub h₂) (h₃.sub h₄), norm_mul]
  refine (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans ?_
  rw [prefactor_norm]
  calc
    _ = (√‖s‖/√s.re) * (2*b * tiny p.base N * ‖s‖ * Real.exp (-s.re)) := by
      field_simp
      ring
    _ ≤ 2 * (2*b * tiny p.base N * ‖s‖ * Real.exp (-s.re)) :=
      mul_le_mul_of_nonneg_right hrt (by positivity)
    _ = _ := by unfold gainCost b; ring

end Pattern

end Inverse

end MMSE
