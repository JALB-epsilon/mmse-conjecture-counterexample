import AZLaw

/-! # Open ambiguity for ordered samples -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design

variable {x : Nine} {A : Chart first (base (trunk x))} {B : Chart Design.second (base (trunk x))}
    {p : Coords → Prop} {a b : ℝ} {U : Set ℝ}

lemma Certificate.Contact.design (h : Certificate.Contact x)
    (ha : 0 < a) (hab : a < b) (hl : discrepancy A B (origin x) a < 0)
    (hr : 0 < discrepancy A B (origin x) b) (hp : ∀ᶠ z in 𝓝 (origin x), p z) :
    ∃ t : Eight, ∀ᶠ T in 𝓝 t, (∀ i, 0 < T i) ∧ StrictMono T ∧ Solves A B p a b T := by
  obtain ⟨S⟩ := scaled_system A B
  obtain ⟨f,hf,hv⟩ := S.branch h standard_allowed
  obtain ⟨e,he,hw⟩ := sign_width (p:=p) (by rw [hf]; exact hp) ha hab hv
    (by rw [hf]; exact hl) (by rw [hf]; exact hr)
  obtain ⟨_,hR,h₁⟩ := matching_near ha hab he hw
  obtain ⟨w,hw,t,ht⟩ := observe_near hR h₁
  exact ⟨t,ht.mono fun _ hT => ⟨hT.1,hT.2.1,hT.2.2.solve hw⟩⟩

lemma ambiguous_near (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ t : Eight, ∀ᶠ T in 𝓝 t, (∀ i, 0 < T i) ∧ StrictMono T ∧ Ambiguous U T := by
  obtain ⟨x,h⟩ := Certificate.contact
  obtain ⟨A⟩ := chart (z₀:=base (trunk x)) first_coeff h.positions.2.1
  obtain ⟨B⟩ := chart (z₀:=base (trunk x)) second_coeff h.positions.2.2.1
  obtain ⟨a,b,ha,hab,hl,hr⟩ := h.crosses A B
  obtain ⟨c,hc,hp⟩ := locate A B hU a b
  obtain ⟨t,ht⟩ := h.design ha hab hl hr hp
  obtain ⟨T,hT⟩ := rescale_near hc ht
  exact ⟨T,hT.mono fun _ hv => ⟨hv.1,hv.2.1,hv.2.2.laws ha hc⟩⟩

lemma ambiguous_open (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ V : Set Eight, IsOpen V ∧ V.Nonempty ∧ ∀ t ∈ V,
      (∀ i, 0 < t i) ∧ StrictMono t ∧ Ambiguous U t := by
  obtain ⟨t,ht⟩ := ambiguous_near hU
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp ht
  exact ⟨V,ho,⟨t,hv⟩,fun _ h => hV h⟩


end Sharp

end Three

end MMSE
