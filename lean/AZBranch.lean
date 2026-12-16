import AZRegular

/-! # Local solution for six prescribed times and a signed gap -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design
open scoped ContDiff

variable {x : Nine} {t : Six} {z₀ : Params}

structure Meets (A : Chart first z₀) (B : Chart Design.second z₀)
    (f : Request → Coords) (v : Request) : Prop where
  cont : ContinuousAt f v
  fit : Fit A B (f v)
  gap : signedGap (f v) = -v.2.2
  low : 0 < v.1 → ∀ i, discrepancy A B (f v) (v.1^2 * v.2.1 i) = 0

namespace Scaled

variable {A : Chart first (base (trunk x))} {B : Chart Design.second (base (trunk x))}
    (S : Scaled A B)

lemma inverse (h : Certificate.Contact x) (ht : t ∈ allowed) :
    ∃ q : Output → Input, ContDiffAt ℝ 1 q (aim (0,t,0)) ∧
      q (aim (0,t,0)) = (0,t,origin x) ∧ ∀ᶠ v in 𝓝 (aim (0,t,0)), S.main (q v) = v := by
  let w : Input := (0,t,origin x)
  have hs := S.regular ht
  have hi := S.kernel h ht
  have hu : Function.Surjective (fderiv ℝ S.main w) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp hi
  let e := (LinearEquiv.ofBijective (fderiv ℝ S.main w).toLinearMap ⟨hi,hu⟩).toContinuousLinearEquiv
  have he : HasFDerivAt S.main (e : Input →L[ℝ] Output) w :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by simp
  rw [← S.value h ht]
  exact ⟨hs.localInverse he hn,hs.to_localInverse he hn,hs.localInverse_apply_image he hn,
    (hs.hasStrictFDerivAt' he hn).eventually_right_inverse⟩

lemma exact {v : Request} {w : Input} (he : S.main w = aim v) :
    roots w.2.2 = 0 ∧ signedGap w.2.2 = -v.2.2 ∧
      (∀ j, S.G j (v.1,v.2.1,w.2.2) = 0) := by
  obtain ⟨ha,ht,hG,hr,hg⟩ := (show w.1 = v.1 ∧ w.2.1 = v.2.1 ∧ (fun j => S.G j w) = 0 ∧
      roots w.2.2 = 0 ∧ signedGap w.2.2 = -v.2.2 by simpa only [main,aim,Prod.mk.injEq] using he)
  refine ⟨hr,hg,fun j => ?_⟩
  rw [← ha,← ht]
  exact congrFun hG j

include S in
lemma branch (h : Certificate.Contact x) (ht : t ∈ allowed) :
    ∃ f : Request → Coords, f (0,t,0) = origin x ∧ ∀ᶠ v in 𝓝 ((0:ℝ),t,(0:ℝ)), Meets A B f v := by
  obtain ⟨q,hq,h₀,he⟩ := S.inverse h ht
  let f (v : Request) := (q (aim v)).2.2
  have hz : f (0,t,0) = origin x := by simp only [f,h₀]
  have hf : ContDiffAt ℝ 1 f (0,t,0) :=
    ((hq.comp _ (aim_smooth.contDiffAt.of_le (by simp))).snd).snd
  have hm : ∀ᶠ v in 𝓝 ((0:ℝ),t,(0:ℝ)), roots (f v) = 0 → Fit A B (f v) :=
    hf.continuousAt.eventually (by rw [hz]; exact h.near A B)
  have hl : ∀ᶠ v : Request in 𝓝 ((0:ℝ),t,(0:ℝ)), v.2.1 ∈ allowed :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually (allowed_open.mem_nhds ht)
  refine ⟨f,hz,?_⟩
  filter_upwards [hm,hl,hf.eventually (by simp),aim_smooth.continuous.continuousAt.eventually he]
    with v hm' hl' hf' he'
  obtain ⟨hr,hg,hG⟩ := S.exact he'
  have hu := hm' hr
  exact ⟨hf'.continuousAt,hu,hg,fun hp => S.recover hp ⟨hl',hu.good⟩ hG⟩

end Scaled


end Sharp

end Three

end MMSE
