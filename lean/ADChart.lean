import ADInverse

/-! # Smooth charts for nearby three-site laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

open scoped ContDiff

abbrev Params := ℝ × ℝ × Point

def first (z : Params) : Triple ℝ := ⟨z.2.2 0+z.2.1,z.2.2 1,z.2.2 2⟩

def second (z : Params) : Triple ℝ := ⟨z.2.2 0,z.2.2 3,z.2.2 4⟩

def base (x : Point) : Params := (1,0,x)

lemma base_first (x : Point) : first (base x) = left x := by simp [first,base,left]
lemma base_second (x : Point) : second (base x) = right x := rfl

structure Coefficients (p : Params → Triple ℝ) : Prop where
  a : ContDiff ℝ ω (fun z => (p z).a)
  b : ContDiff ℝ ω (fun z => (p z).b)
  c : ContDiff ℝ ω (fun z => (p z).c)

lemma first_coeff : Coefficients first := by
  constructor <;> unfold first <;> dsimp <;> fun_prop

lemma second_coeff : Coefficients second := by
  constructor <;> unfold second <;> dsimp <;> fun_prop

private lemma simple {p : Triple ℝ} {x : ℝ} (hp : 0 < p.b) (h : p.cubic x = 0) :
    ∃ b : ℝ, HasDerivAt p.cubic b x ∧ b ≠ 0 := by
  let b := p.quad x + (x-p.c)*(2*x-p.a) - p.b
  refine ⟨b,?_,?_⟩
  · have hq : HasDerivAt p.quad (2*x-p.a) x := by
      convert (((hasDerivAt_id' x).pow 2).sub
        ((hasDerivAt_id' x).const_mul p.a)).sub_const 1 using 1
      norm_num
    convert (((hasDerivAt_id' x).sub_const p.c).mul hq).sub
      ((hasDerivAt_id' x).const_mul p.b) using 1
    unfold b
    ring
  have he : b * p.quad x = p.quad x ^ 2 + p.b*(x^2+1) := by
    unfold b
    unfold Triple.cubic Triple.quad at h
    unfold Triple.quad
    linear_combination (2*x-p.a)*h
  intro hb
  rw [hb,zero_mul] at he
  exact (show 0 < p.quad x ^ 2 + p.b*(x^2+1) by positivity).ne he

structure Chart (p : Params → Triple ℝ) (z₀ : Params) where
  U : Set Params
  openSet : IsOpen U
  mem : z₀ ∈ U
  sites : Fin 3 → Params → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (sites i) U
  weights : ∀ i, ContDiffOn ℝ ∞ (fun z => (p z).w (sites i z)) U
  model : ∀ z ∈ U, ∃ A : Spectrum (p z), ∀ i, A.site i = sites i z

variable {p : Params → Triple ℝ} {z₀ : Params}

lemma chart (hp : Coefficients p) (hb : 0 < (p z₀).b) : Nonempty (Chart p z₀) := by
  obtain ⟨A⟩ := Triple.spectrum hb
  let g (v : Params × ℝ) := (p v.1).cubic v.2
  have hg : ContDiff ℝ ω g := by
    have ha := hp.a.comp (contDiff_fst (F:=ℝ))
    have hb' := hp.b.comp (contDiff_fst (F:=ℝ))
    have hc := hp.c.comp (contDiff_fst (F:=ℝ))
    unfold g Triple.cubic Triple.quad
    exact ((contDiff_snd.sub hc).mul (((contDiff_snd.pow 2).sub
      (ha.mul contDiff_snd)).sub contDiff_const)).sub (hb'.mul contDiff_snd)
  have hs (i : Fin 3) : ∃ f : Params → ℝ, ContDiffAt ℝ ω f z₀ ∧
      f z₀ = A.site i ∧ ∀ᶠ z in 𝓝 z₀, (p z).cubic (f z) = 0 := by
    obtain ⟨b,hb',hn⟩ := simple hb (A.root i)
    exact local_branch (hg.contDiffAt (x:=(z₀,A.site i))) hb' hn (A.root i)
  choose X hx h₀ hc using hs
  have hi : ∀ᶠ z in 𝓝 z₀, Function.Injective (fun i => X i z) := by
    simp only [Function.Injective,eventually_all]
    intro i j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have hn : X i z₀ - X j z₀ ≠ 0 := by rw [h₀,h₀]; exact sub_ne_zero.mpr (A.distinct.ne h)
    filter_upwards [((hx i).continuousAt.sub (hx j).continuousAt).eventually_ne hn] with z hz h'
    exact (hz (sub_eq_zero.mpr h')).elim
  have hw (i : Fin 3) : ContDiffAt ℝ ω (fun z => (p z).w (X i z)) z₀ := by
    have hq : ContDiffAt ℝ ω (fun z => (p z).quad (X i z)) z₀ :=
      (((hx i).pow 2).sub (hp.a.contDiffAt.mul (hx i))).sub contDiffAt_const
    unfold Triple.w
    refine ((contDiffAt_const.add ((hx i).pow 2)).add ((hq.pow 2).div hp.b.contDiffAt hb.ne')).inv ?_
    dsimp
    positivity
  have hh : ∀ᶠ z in 𝓝 z₀, 0 < (p z).b ∧ Function.Injective (fun i => X i z) ∧
      (∀ i, (p z).cubic (X i z) = 0) ∧
      (∀ i, ContDiffAt ℝ ω (X i) z) ∧
      ∀ i, ContDiffAt ℝ ω (fun z => (p z).w (X i z)) z :=
    (hp.b.continuous.continuousAt.eventually (lt_mem_nhds hb)).and
      (hi.and ((eventually_all.mpr hc).and
        ((eventually_all.mpr fun i => (hx i).eventually (by simp)).and
          (eventually_all.mpr fun i => (hw i).eventually (by simp)))))
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp hh
  exact ⟨⟨U,ho,hz,X,fun i z h => ((hU h).2.2.2.1 i).analyticAt.contDiffAt.contDiffWithinAt,
    fun i z h => ((hU h).2.2.2.2 i).analyticAt.contDiffAt.contDiffWithinAt,
    fun z h => ⟨⟨(hU h).1,fun i => X i z,(hU h).2.1,(hU h).2.2.1⟩,fun _ => rfl⟩⟩⟩


end Design

end Three

end MMSE
