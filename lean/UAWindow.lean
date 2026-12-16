import UASites

/-! # Perturbation estimates on a truncated angular region -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Pattern
variable (p : Pattern k d)

/-- A common denominator bound for the ordinary cloud and its adjacent
two-site restriction, with and without the new central atom. -/
structure BlockGuard (N L : ℝ) (s : ℂ) : Prop where
  base : p.base.Guarded L s
  core : p.core.Guarded L s
  full : (p.base.addOrigin (p.tiny_pos N)).Guarded L s
  middle : (p.corePlus N).Guarded L s

lemma block_real (N t : ℝ) : p.BlockGuard N 1 (t : ℂ) :=
  ⟨Cloud.guarded_real _ _, Cloud.guarded_real _ _,
    Cloud.guarded_real _ _, Cloud.guarded_real _ _⟩

lemma side_base (S y : ℝ) : p.base.w 1 * gk S y (side y) ≤ p.base.Dpos S y := by
  simpa only [p.unit_weight (side_mem y)] using
    Cloud.Dpos_single (p.unit_subset (side_mem y)) S y

lemma side_core (S y : ℝ) : p.base.w 1 * gk S y (side y) ≤ p.core.Dpos S y := by
  have h := Cloud.Dpos_single (P := p.core) (u := side y) (side_mem y) S y
  rwa [p.core_weight (side_mem y), p.unit_weight (side_mem y)] at h

lemma tiny_vs_side (N : ℝ) (hS : 0 ≤ S) (y : ℝ) :
    tiny p.base N * gk S y 0 ≤
      2 * Real.exp (-N+S/2) * (p.base.w 1 * gk S y (side y)) := by
  refine (mul_le_mul_of_nonneg_left (side_lower hS y) (p.tiny_pos N).le).trans_eq ?_
  rw [tiny, Real.exp_add]
  ring

lemma tiny_vs_base (N : ℝ) (hS : 0 ≤ S) (y : ℝ) :
    tiny p.base N * gk S y 0 ≤ 2 * Real.exp (-N+S/2) * p.base.Dpos S y :=
  (p.tiny_vs_side N hS y).trans (mul_le_mul_of_nonneg_left (p.side_base S y) (by positivity))

lemma smallness_eventually (C : ℝ) : ∀ᶠ N : ℝ in atTop,
    8*C*Real.exp (-N/8) ≤ 1 := by
  have h : Tendsto (fun N : ℝ => 8*C*Real.exp (-(N/8))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (show (0:ℝ) < 8 by norm_num))).const_mul (8*C)
  simpa [neg_div] using h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))

lemma block_of_bounds (hC : 16 ≤ C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hp : 0 < s.re) (ht : s.re ≤ 7*N/4)
    (hP : p.base.Guarded (2*C) s) (hQ : p.core.Guarded (2*C) s) :
    p.BlockGuard N (4*C+1) s := by
  have hc : 0 < C := by linarith
  have hm : 2*C ≤ 4*C+1 := by linarith
  have hs (y : ℝ) : 2*(2*C) * (tiny p.base N * gk s.re y 0) ≤
      p.base.w 1 * gk s.re y (side y) := by
    refine (mul_le_mul_of_nonneg_left (p.tiny_vs_side N hp.le y) (by positivity :
      0 ≤ 2*(2*C))).trans ?_
    rw [← mul_assoc]
    refine mul_le_of_le_one_left
      (mul_nonneg (p.base.pos 1 p.pos).le (gk_pos _ _ _).le) ?_
    calc
      _ = 8*C*Real.exp (-N+s.re/2) := by ring
      _ ≤ 8*C*Real.exp (-N/8) := by gcongr; linarith
      _ ≤ 1 := hN
  refine ⟨hP.mono hm, hQ.mono hm, ?_, ?_⟩
  · exact (hP.addOrigin p.no_origin (p.tiny_pos N) (by linarith)
      (fun y => (hs y).trans (p.side_base _ y))).mono (by linarith)
  · exact (hQ.addOrigin p.no_origin_core (p.tiny_pos N) (by linarith)
      (fun y => (hs y).trans (p.side_core _ y))).mono (by linarith)

lemma block_eventually (hP : p.base.Controlled C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : Sector C s) (ht : s.re < 7*N/4) :
    ∀ᶠ z in 𝓝 s, p.BlockGuard N (4*C+1) z := by
  filter_upwards [hP.guarded_eventually hs, (p.core_control hP).guarded_eventually hs,
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs.pos),
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds ht)] with z ha hb hc hd
  exact p.block_of_bounds hs.large hN hc hd.le ha hb

/-- Profile increment caused by the new atom in the entire ordinary cloud. -/
def insertGain (N : ℝ) (s : ℂ) : ℂ :=
  (p.base.addOrigin (p.tiny_pos N)).B s - p.base.B s

/-- Profile increment when only the adjacent ordinary atoms are retained. -/
def midGain (N : ℝ) (s : ℂ) : ℂ := (p.corePlus N).B s - p.core.B s

lemma insertGain_analytic (hP : p.base.Controlled C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : Sector C s) (ht : s.re < 7*N/4) :
    AnalyticAt ℂ (p.insertGain N) s := by
  have hg := p.block_eventually hP hN hs ht
  exact (Cloud.B_analytic_of_guarded hs.pos (hg.mono fun _ h => h.full)).sub (hP.B_analytic hs)

lemma midGain_analytic (hP : p.base.Controlled C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : Sector C s) (ht : s.re < 7*N/4) :
    AnalyticAt ℂ (p.midGain N) s := by
  have hg := p.block_eventually hP hN hs ht
  exact (Cloud.B_analytic_of_guarded hs.pos (hg.mono fun _ h => h.middle)).sub
    ((p.core_control hP).B_analytic hs)

end Pattern

end Inverse

end MMSE
