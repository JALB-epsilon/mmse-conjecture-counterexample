import MHarmonic

/-! # Identification of finite binary spectra at one distance -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {A : Finset ι} {B : Finset κ} {q p : ι → ℝ} {r w : κ → ℝ}
  {s a t u v : ℝ}

variable {C T : ℝ}

def superpose (A : Finset ι) (a : ℝ) (q p : ι → ℝ) (s : ℝ) :=
  ∑ i ∈ A, p i*transform a (q i) s

def sound (A : Finset ι) (a : ℝ) (q p : ι → ℝ) := chorus A (fun i => q i/a) p

lemma integrate_sound (hs : 0 < s) (A : Finset ι) (a : ℝ) (q p : ι → ℝ) :
    Integrable (warm (weightedWave a (sound A a q p)) s) ∧
    superpose A a q p s =
      Real.exp (-s*rate a)*∫ t, warm (weightedWave a (sound A a q p)) s t := by
  let f := fun i t => p i*spec a (q i) s t
  have hh (i) (_ : i ∈ A) : Integrable (f i) := (spec_int hs _ _).const_mul _
  have hu : (fun t => Real.exp (-s*rate a)*warm (weightedWave a (sound A a q p)) s t) =
      (fun t => ∑ i ∈ A, f i t) := by
    ext t
    simp only [warm,weightedWave,sound,chorus,Finset.mul_sum,f,spec_factor]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show q i/a*t = q i*(t/a) by ring]
    ring
  constructor
  · apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos (-s*rate a)).ne') _).mp
    rw [hu]
    exact integrable_finset_sum _ hh
  rw [←integral_const_mul,hu,integral_finset_sum A hh]
  simp only [f,integral_const_mul,superpose,transform]

def closeExp (f g : ℝ → ℝ) (T : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ s : ℝ in atTop, |f s-g s| ≤ C*Real.exp (-s*T)

lemma closeExp.swap {f g : ℝ → ℝ} (h : closeExp f g T) : closeExp g f T := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.mono fun s hs => by rwa [abs_sub_comm]⟩

lemma closeExp.frequency (h : closeExp (superpose A a q p) (superpose B a r w) T)
    (ht : rate a < T) : sound A a q p =ᶠ[𝓝 0] sound B a r w := by
  obtain ⟨C,_,he⟩ := h
  let F := sound A a q p - sound B a r w
  have ha : AnalyticAt ℝ F 0 := (chorus_analytic _ _ _).sub (chorus_analytic _ _ _)
  have hev (t) : F (-t) = F t := by simp [F,sound,chorus_neg]
  have hm (s) : warm (weightedWave a F) s =
      warm (weightedWave a (sound A a q p)) s - warm (weightedWave a (sound B a r w)) s := by
    ext t
    simp only [F,warm,weightedWave,Pi.sub_apply,mul_sub]
  have hi (s) (hs : 0 < s) : Integrable (warm (weightedWave a F) s) := by
    rw [hm]
    exact (integrate_sound hs _ _ _ _).1.sub (integrate_sound hs _ _ _ _).1
  have hu : ∃ᶠ s : ℝ in atTop, |∫ t, warm (weightedWave a F) s t| ≤ C*Real.exp (-s*(T-rate a)) := by
    apply (he.and_eventually (eventually_gt_atTop 0)).mono
    rintro s ⟨h1,hs⟩
    obtain ⟨ia,ha⟩ := integrate_sound hs A a q p
    obtain ⟨ib,hb⟩ := integrate_sound hs B a r w
    rw [ha,hb,←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at h1
    rw [hm,integral_sub' ia ib]
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-s*rate a))
    rwa [mul_left_comm (Real.exp _),←Real.exp_add,show -s*rate a+-s*(T-rate a) = -s*T by ring]
  exact (analytic_test (sub_pos.mpr ht) ha hev hi hu).mono fun t h => sub_eq_zero.mp h

lemma closeExp.distinct (h : closeExp (superpose A a q p) (superpose B a r w) T)
    (ht : rate a < T) (ha : 0 < a)
    (hu : Set.InjOn (fun i => |q i|) ↑A) (hv : Set.InjOn (fun j => |r j|) ↑B)
    {i : ι} (hi : i ∈ A) (hp : 0 < p i) :
    ∃ j ∈ B, |r j| = |q i| ∧ w j = p i := by
  have hg (x y : ℝ) : (x/a)^2 = (y/a)^2 ↔ |x| = |y| := by
    rw [div_pow,div_pow,div_left_inj' (by positivity),sq_eq_sq_iff_abs_eq_abs]
  have hx : Set.InjOn (fun i => (q i/a)^2) ↑A :=
    fun _ h1 _ h2 he => hu h1 h2 ((hg _ _).mp he)
  have hy : Set.InjOn (fun j => (r j/a)^2) ↑B :=
    fun _ h1 _ h2 he => hv h1 h2 ((hg _ _).mp he)
  obtain ⟨j,hj,hr,hw⟩ := chorus_match (h.frequency ht) hx hy hi hp
  exact ⟨j,hj,(hg _ _).mp hr,hw⟩


end MMSE
