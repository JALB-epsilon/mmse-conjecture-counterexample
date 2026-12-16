import AZKernel

/-! # Regularity of the map with the signed gap as one target -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design
open scoped ContDiff

abbrev Output := ℝ × Six × Six × (Fin 4 → ℝ) × ℝ
abbrev Request := ℝ × Six × ℝ

def aim (v : Request) : Output := (v.1,v.2.1,0,0,-v.2.2)

lemma aim_smooth : ContDiff ℝ ∞ aim := by unfold aim; fun_prop

lemma dimension : Module.finrank ℝ Input = Module.finrank ℝ Output := by
  norm_num [Input,Coords,Output,Nine,Six,Module.finrank_prod,Module.finrank_pi]

namespace Scaled

variable {x : Nine} {t : Six} {A : Chart first (base (trunk x))}
    {B : Chart Design.second (base (trunk x))} (S : Scaled A B)

def main (w : Input) : Output :=
  (w.1,w.2.1,fun j => S.G j w,roots w.2.2,signedGap w.2.2)

lemma initial_mem (ht : t ∈ allowed) : (t,origin x) ∈ region A B :=
  ⟨ht,domain_mem A B one_pos⟩

lemma regular (ht : t ∈ allowed) : ContDiffAt ℝ 1 S.main (0,t,origin x) := by
  have hv : ContDiffOn ℝ ∞ S.main (cylinder (region A B)) :=
    contDiffOn_fst.prodMk ((show ContDiffOn ℝ ∞ (fun w : Input => w.2.1)
      (cylinder (region A B)) from by fun_prop).prodMk ((contDiffOn_pi.mpr S.smooth).prodMk
        ((roots_smooth.comp_contDiffOn (by fun_prop)).prodMk
          (gap_smooth.comp_contDiffOn (by fun_prop)))))
  exact (hv.contDiffAt ((isOpen_univ.prod (region_open A B)).mem_nhds
    ⟨mem_univ _,initial_mem ht⟩)).of_le (by simp)

lemma value (h : Certificate.Contact x) (ht : t ∈ allowed) :
    S.main (0,t,origin x) = aim (0,t,0) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext h.roots_zero ?_)))
  · exact funext fun j => (S.initial j _ (initial_mem ht)).trans (h.initial j)
  simpa only [aim,main,neg_zero] using h.gap_zero

lemma kernel (h : Certificate.Contact x) (ht : t ∈ allowed) :
    Function.Injective (fderiv ℝ S.main (0,t,origin x)) := by
  refine injective_test ((S.regular ht).differentiableAt (by simp)) ?_
  rintro ⟨a,u,v⟩ hd
  have ha : a = 0 := (line_deriv 0 a).unique (proj_first hd)
  have hu : u = 0 := (line_deriv t u).unique (proj_first (proj_second hd))
  subst a u
  have H := proj_second (proj_second hd)
  have hv : v = 0 := by
    refine h.augmented_kernel v ?_ ?_ ?_
    · intro n hn hn'
      obtain ⟨j,rfl⟩ := exists_degree hn hn'
      have he := hasDerivAt_pi.mp (proj_first H) j
      have hh : HasDerivAt (fun s : ℝ => S.G j (0,t,origin x+s • v)) 0 0 := by
        simpa only [main,Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero] using he
      refine hh.congr_of_eventuallyEq ?_
      have hm : reduce ⁻¹' domain A B ∈ 𝓝 (origin x) :=
        ((domain_open A B).preimage reduce_smooth.continuous).mem_nhds (initial_mem ht).2
      have hmem : ∀ᶠ s : ℝ in 𝓝 0, origin x+s • v ∈ reduce ⁻¹' domain A B :=
        (line_deriv (origin x) v).continuousAt.eventually (by simpa)
      filter_upwards [hmem] with s hs
      exact (S.initial j (t,_) ⟨ht,hs⟩).symm
    · exact fun j => hasDerivAt_pi.mp (proj_first (proj_second H)) j
    exact proj_second (proj_second H)
  subst v
  rfl

end Scaled


end Sharp

end Three

end MMSE
