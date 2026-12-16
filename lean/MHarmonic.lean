import MHeatTest

/-! # Separating squared frequencies of a finite cosine sum -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {A : Finset ι} {B : Finset κ} {q p : ι → ℝ} {r w : κ → ℝ}
  {s a t u v : ℝ}

def chorus (A : Finset ι) (q p : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ A, p i*Real.cos (q i*t)

def firstDeriv (A : Finset ι) (q p : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ A, -(p i*q i)*Real.sin (q i*t)

lemma chorus_neg (A : Finset ι) (q p : ι → ℝ) (t : ℝ) :
    chorus A q p (-t) = chorus A q p t := by simp [chorus]

lemma chorus_analytic (A : Finset ι) (q p : ι → ℝ) : AnalyticAt ℝ (chorus A q p) 0 := by
  let g := fun i t => p i*Real.cos (q i*t)
  have hg (i) : AnalyticAt ℝ (g i) 0 := analyticAt_const.mul
    (Real.analyticAt_cos.comp ((analyticAt_const (v:=q i)).mul analyticAt_id))
  have he : chorus A q p = ∑ i ∈ A, g i := by ext; simp [chorus,g]
  rw [he]
  exact A.analyticAt_sum fun i _ => hg i

lemma chorus_d (A : Finset ι) (q p : ι → ℝ) :
    deriv (chorus A q p) = firstDeriv A q p := by
  ext x
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum (A:=fun i t => p i*Real.cos (q i*t))
  intro i _
  convert (((hasDerivAt_id' x).const_mul (q i)).cos.const_mul (p i)) using 1
  ring

lemma chorus_dd (A : Finset ι) (q p : ι → ℝ) :
    deriv (deriv (chorus A q p)) = chorus A q (fun i => -(p i*(q i)^2)) := by
  rw [chorus_d]
  ext x
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum (A:=fun i t => -(p i*q i)*Real.sin (q i*t))
  intro i _
  convert (((hasDerivAt_id' x).const_mul (q i)).sin.const_mul (-(p i*q i))) using 1
  ring

lemma chorus_op (A : Finset ι) (q p : ι → ℝ) (u t : ℝ) :
    chorus A q (fun i => p i*(u-(q i)^2)) t =
      u*chorus A q p t + deriv (deriv (chorus A q p)) t := by
  rw [chorus_dd,chorus,chorus,chorus,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma chorus_filter (he : chorus A q p =ᶠ[𝓝 0] chorus B r w) (u : ℝ) :
    chorus A q (fun i => p i*(u-(q i)^2)) =ᶠ[𝓝 0]
      chorus B r (fun j => w j*(u-(r j)^2)) := by
  filter_upwards [he,he.deriv.deriv] with t h h'
  rw [chorus_op,chorus_op,h,h']

def kill (D : Finset ℝ) (v : ℝ) := ∏ z ∈ D, (z-v)

lemma chorus_kill (he : chorus A q p =ᶠ[𝓝 0] chorus B r w) (D : Finset ℝ) :
    chorus A q (fun i => p i*kill D ((q i)^2)) =ᶠ[𝓝 0]
      chorus B r (fun j => w j*kill D ((r j)^2)) := by
  induction D using Finset.induction_on with
  | empty => simpa [kill] using he
  | @insert u D hu ih =>
    simpa only [kill,Finset.prod_insert hu,mul_assoc,mul_comm,mul_left_comm] using
      chorus_filter ih u


lemma kill_zero {D : Finset ℝ} (hv : v ∈ D) : kill D v = 0 :=
  Finset.prod_eq_zero hv (sub_self v)

lemma kill_ne {D : Finset ℝ} (hv : v ∉ D) : kill D v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hz => sub_ne_zero.mpr fun e => hv (e ▸ hz)

def groupAt (A : Finset ι) (q p : ι → ℝ) (v : ℝ) :=
  ∑ i ∈ A with (q i)^2 = v, p i

lemma killed_value {D : Finset ℝ} (hD : ∀ i ∈ A, (q i)^2 ≠ v → (q i)^2 ∈ D) (p : ι → ℝ) :
    chorus A q (fun i => p i*kill D ((q i)^2)) 0 = groupAt A q p v*kill D v := by
  simp only [chorus,mul_zero,Real.cos_zero,mul_one,groupAt,Finset.sum_mul,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases he : (q i)^2 = v
  · simp [he]
  simp [he,kill_zero (hD i hi he)]

lemma chorus_group (he : chorus A q p =ᶠ[𝓝 0] chorus B r w) (v : ℝ) :
    groupAt A q p v = groupAt B r w v := by
  let D := ((A.image (fun i => (q i)^2)) ∪ (B.image (fun j => (r j)^2))).erase v
  have ha (i) (hi : i ∈ A) (hn : (q i)^2 ≠ v) : (q i)^2 ∈ D :=
    Finset.mem_erase.mpr ⟨hn,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩
  have hb (j) (hj : j ∈ B) (hn : (r j)^2 ≠ v) : (r j)^2 ∈ D :=
    Finset.mem_erase.mpr ⟨hn,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)⟩
  apply mul_right_cancel₀ (kill_ne (show v ∉ D from Finset.notMem_erase _ _))
  rw [←killed_value ha,←killed_value hb]
  exact (chorus_kill he D).eq_of_nhds

lemma group_single {i : ι} (hi : i ∈ A) (he : (q i)^2 = v)
    (hin : Set.InjOn (fun k => (q k)^2) ↑A) (p : ι → ℝ) :
    groupAt A q p v = p i := by
  have h : A.filter (fun j => (q j)^2 = v) = {i} := by
    ext j
    rw [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun hj => hin hj.1 hi (hj.2.trans he.symm),by rintro rfl;exact ⟨hi,he⟩⟩
  simp [groupAt,h]

lemma chorus_match (he : chorus A q p =ᶠ[𝓝 0] chorus B r w)
    (ha : Set.InjOn (fun k => (q k)^2) ↑A) (hb : Set.InjOn (fun k => (r k)^2) ↑B)
    {i : ι} (hi : i ∈ A) (hp : 0 < p i) :
    ∃ j ∈ B, (r j)^2 = (q i)^2 ∧ w j = p i := by
  have h := chorus_group he ((q i)^2)
  rw [group_single hi rfl ha] at h
  by_cases hv : ∃ j ∈ B, (r j)^2 = (q i)^2
  · obtain ⟨j,hj,hv⟩ := hv
    exact ⟨j,hj,hv,(group_single hj hv hb w).symm.trans h.symm⟩
  have hz : (B.filter (fun j => (r j)^2 = (q i)^2)) = ∅ := by
    ext j
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun hj => hv ⟨j,hj⟩
  simp [groupAt,hz,hp.ne'] at h

end MMSE
