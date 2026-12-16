import AZOpen

/-! # The realized laws and uniform localization of their supports -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design

variable {x : Nine} {A : Chart first (base (trunk x))} {B : Chart Design.second (base (trunk x))}
    {p : Coords → Prop} {a b c : ℝ} {t : Eight} {U : Set ℝ}

def Solves (A : Chart first (base (trunk x))) (B : Chart Design.second (base (trunk x)))
    (p : Coords → Prop) (a b : ℝ) (t : Eight) :=
  ∃ r ∈ Icc a b, ∃ z, Fit A B z ∧ p z ∧ discrepancy A B z a < 0 ∧
    ∀ i, discrepancy A B z (r*t i) = 0

lemma Matches.solve {w : ℝ} (h : Matches A B p a b (observe w t)) (hw : 0 < w) :
    Solves A B p a b t := by
  obtain ⟨r,hr,z,hz,hp,hd,hl,h₁,h₂⟩ := h
  have he (i : Fin 6) : discrepancy A B z (r*t (smallIndex i)) = 0 := by
    have hi := hl hw i
    simpa only [observe,mul_div_cancel₀ _ (pow_ne_zero 2 hw.ne')] using hi
  refine ⟨r,hr,z,hz,hp,hd,fun i => ?_⟩
  fin_cases i
  · exact he 0
  · exact he 1
  · exact he 2
  · exact he 3
  · exact he 4
  · exact he 5
  · exact h₁
  exact h₂

def Located (A : Chart first (base (trunk x))) (B : Chart Design.second (base (trunk x)))
    (U : Set ℝ) (a b c : ℝ) (z : Coords) :=
  ∀ r ∈ Icc a b, (A.priorAt (c * √r * z.1) (reduce z)).support ⊆ U ∧
    (B.priorAt (c * √r) (reduce z)).support ⊆ U

lemma locate (A : Chart first (base (trunk x))) (B : Chart Design.second (base (trunk x)))
    (hU : U ∈ 𝓝 (0:ℝ)) (a b : ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ z in 𝓝 (origin x), Located A B U a b c z := by
  have hA := A.nearby hU (r:=fun v => v.1*v.2.1) (by fun_prop) (by simp)
  have hB := B.nearby hU continuous_fst rfl
  let Y (w : (ℝ × Coords) × ℝ) := (w.1.1 * √w.2,reduce w.1.2)
  have hc : Continuous Y :=
    (show Continuous (fun w : (ℝ × Coords) × ℝ => w.1.1 * √w.2) by fun_prop).prodMk
      (reduce_smooth.continuous.comp (by fun_prop))
  have hl : ∀ᶠ v in 𝓝 ((0:ℝ),origin x), Located A B U a b v.1 v.2 := by
    refine tube (p:=fun w : (ℝ × Coords) × ℝ =>
      (A.priorAt ((Y w).1*(Y w).2.1) (Y w).2).support ⊆ U ∧
      (B.priorAt (Y w).1 (Y w).2).support ⊆ U) isCompact_Icc ?_
    intro r _
    have ht : Tendsto Y (𝓝 (((0:ℝ),origin x),r)) (𝓝 ((0:ℝ),base (trunk x))) := by
      simpa only [ContinuousAt,Y,zero_mul,reduce_origin] using
        (show ContinuousAt Y (((0:ℝ),origin x),r) from hc.continuousAt)
    exact ht.eventually (hA.and hB)
  rw [nhds_prod_eq] at hl
  obtain ⟨P,hP,Q,hQ,hh⟩ := eventually_prod_iff.mp hl
  obtain ⟨c,hc,hc'⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
    (hP.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨c,hc,hQ.mono fun _ hz => hh hc' hz⟩

def Ambiguous (U : Set ℝ) (t : Eight) : Prop :=
  ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
    μ.support ⊆ U ∧ ν.support ⊆ U ∧ ¬congruent μ ν ∧
    ∀ i, mmse μ (t i) = mmse ν (t i)

lemma Solves.laws (h : Solves A B (Located A B U a b c) a b (dilation c t))
    (ha : 0 < a) (hc : 0 < c) : Ambiguous U t := by
  obtain ⟨r,hr,z,hz,hs,hd,he⟩ := h
  have hp : 0 < r := ha.trans_le hr.1
  have hq := mul_pos hc (Real.sqrt_pos.mpr hp)
  let w := reduce z
  have hw : w ∈ domain A B := hz.good
  obtain ⟨hf,hn⟩ := A.exact_card hw.1.1 (mul_pos hq hw.2)
  obtain ⟨hg,hm⟩ := B.exact_card hw.1.2 hq
  obtain ⟨h₁,h₂⟩ := hs r hr
  refine ⟨A.priorAt (c*√r*w.1) w,B.priorAt (c*√r) w,A.probability hw.1.1 _,
    B.probability hw.1.2 _,hf,hg,hn,hm,h₁,h₂,
    different_scaled A B hq hw (s:=a) (sub_neg.mp hd).ne,fun i => ?_⟩
  rw [← A.as_law hw.1.1,← B.as_law hw.1.2,A.dilate _ hq]
  have hb := B.dilate w hq 1 (t i)
  rw [mul_one] at hb
  rw [hb,mul_pow,Real.sq_sqrt hp.le,mul_comm (c^2),mul_assoc r (c^2) (t i)]
  exact congrArg (fun x => r*c^2*x) (sub_eq_zero.mp (he i))


end Sharp

end Three

end MMSE
