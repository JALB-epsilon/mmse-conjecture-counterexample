import ADKernel

/-! # The inverse-function step for prescribed observation times -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

open scoped ContDiff

lemma dimension : Module.finrank ℝ (ℝ × Params) = Module.finrank ℝ (ℝ × Vec) := by
  norm_num [Params,Point,Vec,Module.finrank_prod,Module.finrank_pi]

namespace System

variable {x : Point} {t : Vec} {A : Chart first (base x)} {B : Chart second (base x)}
    (S : System t A B)

def target (v : ℝ × Params) : ℝ × Vec := (v.1,fun j => S.G j v)

lemma center : base x ∈ domain A B := domain_mem A B one_pos

lemma regular : ContDiffAt ℝ ∞ S.target (0,base x) := by
  have ht : ContDiffOn ℝ ∞ S.target (cylinder (domain A B)) :=
    contDiffOn_fst.prodMk (contDiffOn_pi.mpr S.smooth)
  exact ht.contDiffAt ((isOpen_univ.prod (domain_open A B)).mem_nhds ⟨mem_univ _,center⟩)

lemma value (h : Contact x) : S.target (0,base x) = 0 :=
  Prod.ext rfl (funext fun j => (S.initial j _ center).trans
    (h.enhanced _ (Nat.lt_succ_of_le (degree_le j))))

lemma kernel (h : Contact x) :
    Function.Injective (fderiv ℝ S.target (0,base x)) := by
  refine injective_test (S.regular.differentiableAt (by simp)) ?_
  rintro ⟨u,v⟩ hd
  have h₁ : HasDerivAt (fun s : ℝ => s*u) 0 0 := by
    simpa only [target,Prod.fst_add,Prod.smul_fst,smul_eq_mul,zero_add] using proj_first hd
  have hu := ((hasDerivAt_id' (0:ℝ)).mul_const u).unique h₁
  rw [one_mul] at hu
  subst u
  have hv : v = 0 := by
    refine h.coeff_kernel v fun n hn hn' => ?_
    obtain ⟨j,rfl⟩ := exists_degree hn hn'
    have he := hasDerivAt_pi.mp (proj_second hd) j
    have hh : HasDerivAt (fun s : ℝ => S.G j (0,base x+s • v)) 0 0 := by
      simpa only [target,Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero] using he
    refine hh.congr_of_eventuallyEq ?_
    have hm : domain A B ∈ 𝓝 (base x) := (domain_open A B).mem_nhds center
    have hmem : ∀ᶠ s : ℝ in 𝓝 0, base x + s • v ∈ domain A B :=
      (line_deriv (base x) v).continuousAt.eventually (by simpa)
    filter_upwards [hmem] with s hs
    exact (S.initial j _ hs).symm
  subst v
  rfl

lemma local_image (h : Contact x) :
    map S.target (𝓝 (0,base x)) = 𝓝 0 := by
  have hder := S.regular.hasStrictFDerivAt (by simp)
  rw [hder.map_nhds_eq_of_surj, S.value h]
  exact LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp (S.kernel h))

include S in
lemma solve (h : Contact x) {p : ℝ × Params → Prop}
    (hp : ∀ᶠ v in 𝓝 (0,base x), p v) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ z ∈ domain A B, p (a,z) ∧
      ∀ i, A.response (a*z.1) z (t i) = B.response a z (t i) := by
  let U := {v : ℝ × Params | v.2 ∈ domain A B ∧ p v}
  have hu : U ∈ 𝓝 ((0:ℝ),base x) :=
    ((show Tendsto Prod.snd (𝓝 ((0:ℝ),base x)) (𝓝 (base x)) from
      continuous_snd.continuousAt).eventually
      (eventually_mem_set.mpr ((domain_open A B).mem_nhds center))).and hp
  have hi : S.target '' U ∈ 𝓝 0 := by
    rw [← S.local_image h]
    exact image_mem_map hu
  have ht : Tendsto (fun a : ℝ => (a,(0:Vec))) (𝓝[>] 0) (𝓝 0) :=
    down.prodMk_nhds tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin,ht hi] with a ha hmem
  obtain ⟨⟨b,z⟩,⟨hz,hp'⟩,he⟩ := hmem
  have hb : b = a := congrArg Prod.fst he
  subst b
  exact ⟨z,hz,hp',S.recover ha hz (congrFun (congrArg Prod.snd he))⟩

end System

end Design

end Three

end MMSE
