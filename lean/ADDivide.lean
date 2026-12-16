import ADIntegral

/-! # Smooth division by powers of the common scale -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {f : ℝ × E → ℝ}

abbrev cylinder (U : Set E) : Set (ℝ × E) := univ ×ˢ U

private def slopeKernel (f : ℝ × E → ℝ) (z : (ℝ × E) × ℝ) : ℝ :=
  fderiv ℝ f (z.2*z.1.1,z.1.2) ((1:ℝ),0)

private def divided (f : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  ∫ u in Icc (0:ℝ) 1, slopeKernel f (z,u)

omit [FiniteDimensional ℝ E] in
private lemma slope_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (cylinder U)) :
    ContDiffOn ℝ ∞ (slopeKernel f) (cylinder U ×ˢ univ) := by
  have h := (contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_univ.prod ho)).mp hf
  let g (z : (ℝ × E) × ℝ) := (z.2*z.1.1,z.1.2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hp := h.2.comp (hg.contDiffOn (s:=cylinder U ×ˢ univ)) (fun z hz =>
    ⟨mem_univ _,hz.1.2⟩)
  exact hp.clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] in
private lemma divided_identity (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (cylinder U))
    (t : ℝ) {x : E} (hx : x ∈ U) :
    t * divided f (t,x) = f (t,x) - f (0,x) := by
  have hd (u : ℝ) : HasDerivAt (fun u => f (u*t,x)) (t * slopeKernel f ((t,x),u)) u := by
    have hg : HasDerivAt (fun v : ℝ => (v*t,x)) (t,(0:E)) u :=
      (by simpa using (hasDerivAt_id' u).mul_const t : HasDerivAt (fun v : ℝ => v*t) t u).prodMk
        (hasDerivAt_const u x)
    have hj := hf.differentiableOn (by simp) |>.differentiableAt
      ((isOpen_univ.prod ho).mem_nhds (show (u*t,x) ∈ cylinder U from ⟨mem_univ _,hx⟩))
    have he := hj.hasFDerivAt.comp_hasDerivAt u hg
    rw [show (t,(0:E)) = t • ((1:ℝ),(0:E)) by simp,map_smul,smul_eq_mul] at he
    exact he
  have hc : Continuous (fun u => slopeKernel f ((t,x),u)) := by
    apply continuousOn_univ.mp
    exact (slope_smooth ho hf).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ _ => ⟨⟨mem_univ _,hx⟩,mem_univ _⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun u _ => hd u)
    ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_const_mul,one_mul,zero_mul] at h
  exact h

omit [FiniteDimensional ℝ E] in
private lemma at_origin (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (cylinder U))
    {x : E} (hx : x ∈ U) :
    Tendsto (fun t => f (t,x)) (𝓝[>] (0:ℝ)) (𝓝 (f (0,x))) := by
  have h := hf.continuousOn.continuousAt
    ((isOpen_univ.prod ho).mem_nhds (show (0,x) ∈ cylinder U from ⟨mem_univ _,hx⟩))
  exact h.tendsto.comp ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
    nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)

theorem smooth_divide (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (cylinder U))
    (n : ℕ) (c : E → ℝ)
    (hc : ∀ x ∈ U, Tendsto (fun t => f (t,x)/t^n) (𝓝[>] 0) (𝓝 (c x))) :
    ∃ g : ℝ × E → ℝ, ContDiffOn ℝ ∞ g (cylinder U) ∧
      (∀ x ∈ U, g (0,x) = c x) ∧ ∀ x ∈ U, ∀ t ≠ 0, g (t,x) = f (t,x)/t^n := by
  induction n generalizing f with
  | zero =>
    refine ⟨f,hf,fun x hx => tendsto_nhds_unique (at_origin ho hf hx) ?_,by simp⟩
    simpa using hc x hx
  | succ n ih =>
    have hd : ContDiffOn ℝ ∞ (divided f) (cylinder U) :=
      smooth_integral (isOpen_univ.prod ho) (slope_smooth ho hf)
    have hz (x : E) (hx : x ∈ U) : f (0,x) = 0 := by
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have h := (hc x hx).mul (ht.pow (n+1))
      rw [zero_pow (Nat.succ_ne_zero _),mul_zero] at h
      refine tendsto_nhds_unique (at_origin ho hf hx) (h.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_mul_cancel₀ _ (pow_ne_zero _ (show 0 < t from ht).ne')
    have he (x : E) (hx : x ∈ U) (t : ℝ) (ht : t ≠ 0) :
        divided f (t,x)/t^n = f (t,x)/t^(n+1) := by
      have h := divided_identity ho hf t hx
      rw [hz x hx,sub_zero] at h
      rw [← h,pow_succ]
      field_simp
    have hh (x : E) (hx : x ∈ U) :
        Tendsto (fun t => divided f (t,x)/t^n) (𝓝[>] 0) (𝓝 (c x)) := by
      refine (hc x hx).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (he x hx t (show 0 < t from ht).ne').symm
    obtain ⟨g,hg,h₀,h₁⟩ := ih hd hh
    exact ⟨g,hg,h₀,fun x hx t ht => (h₁ x hx t ht).trans (he x hx t ht)⟩


end Design

end Three

end MMSE
