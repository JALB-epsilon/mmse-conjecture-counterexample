import MShort

/-! # The Fourier factor of a binary Gaussian channel -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def profile (u : ℝ) := (Real.exp u+Real.exp (-u))⁻¹
def kappa (t : ℝ) := (∫ u, profile u*Real.cos (2*u*t))/π
def heat (s t : ℝ) := Real.exp (-s*t^2/2)
def rate (a : ℝ) := a^2/8
def level (a t : ℝ) := rate a+t^2/2

lemma profile_pos (u : ℝ) : 0 < profile u := by unfold profile; positivity
lemma profile_neg (u : ℝ) : profile (-u) = profile u := by simp [profile,add_comm]
lemma profile_cont : Continuous profile := by
  unfold profile
  exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)

lemma profile_int : Integrable profile := by
  rw [← integrableOn_univ,← show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi,integrableOn_union]
  constructor
  · apply (integrableOn_exp_Iic 0).mono' profile_cont.aestronglyMeasurable
    exact ae_of_all _ fun u => by
      rw [Real.norm_eq_abs,abs_of_pos (profile_pos _),profile]
      exact (inv_anti₀ (Real.exp_pos (-u))
        (le_add_of_nonneg_left (Real.exp_pos u).le)).trans_eq (by simp [Real.exp_neg])
  apply (integrableOn_exp_neg_Ioi 0).mono' profile_cont.aestronglyMeasurable
  exact ae_of_all _ fun u => by
    rw [Real.norm_eq_abs,abs_of_pos (profile_pos _),profile,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos u) (le_add_of_nonneg_right (by positivity))

lemma cos_bound (hp : 0 ≤ p) (t : ℝ) : |p*Real.cos t| ≤ p := by
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (Real.abs_cos_le_one t)

lemma int_cos (hf : Integrable f) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun u => f u*Real.cos (g u)) :=
  hf.mul_bdd (c:=1) (by fun_prop)
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

lemma kappa_zero : kappa 0 = (∫ u, profile u)/π := by simp [kappa]

lemma kappa_pos : 0 < kappa 0 := by
  rw [kappa_zero]
  refine div_pos ((integral_pos_iff_support_of_nonneg (fun u => (profile_pos u).le)
    profile_int).mpr ?_) Real.pi_pos
  rw [show Function.support profile = univ from eq_univ_of_forall fun u => (profile_pos u).ne']
  exact (isOpen_univ.measure_pos (μ:=volume) univ_nonempty)

lemma kappa_cont : Continuous kappa := by
  apply Continuous.div_const
  exact continuous_of_dominated (bound:=profile) (fun _ => by
    have := profile_cont
    fun_prop)
    (fun _ => ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact cos_bound (profile_pos u).le _)
    profile_int (ae_of_all _ fun _ => by fun_prop)

lemma kappa_bound (t : ℝ) : |kappa t| ≤ kappa 0 := by
  rw [kappa_zero,kappa,abs_div,abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans
    (integral_mono (int_cos profile_int (g:=fun u => 2*u*t) (by fun_prop)).abs profile_int
      (fun u => cos_bound (profile_pos u).le _))) Real.pi_pos.le

lemma kappa_even (t : ℝ) : kappa (-t) = kappa t := by
  simp [kappa,mul_neg]

lemma kappa_shift (r t : ℝ) :
    (∫ u, profile u*Real.cos ((2*u+r)*t)) = π*kappa t*Real.cos (r*t) := by
  let F := fun u => profile u*Real.cos ((2*u+r)*t)
  let G := fun u => profile u*Real.cos ((2*(-u)+r)*t)
  have hF : Integrable F := int_cos profile_int (g:=fun u => (2*u+r)*t) (by fun_prop)
  have hG : Integrable G := int_cos profile_int (g:=fun u => (2*(-u)+r)*t) (by fun_prop)
  have he : (∫ u, G u) = ∫ u, F u := by
    simpa only [F,G,profile_neg] using integral_neg_eq_self F (volume : Measure ℝ)
  have h1 (u : ℝ) : F u+G u = profile u*Real.cos (2*u*t)*(2*Real.cos (r*t)) := by
    unfold F G
    rw [add_mul,add_mul (2*(-u)),Real.cos_add,Real.cos_add, mul_neg,neg_mul,Real.cos_neg,Real.sin_neg]
    ring
  have ht := integral_add hF hG
  simp only [h1,integral_mul_const,he] at ht
  rw [kappa,mul_div_cancel₀ _ Real.pi_pos.ne']
  unfold F at ht
  linarith

lemma heat_int (hs : 0 < s) : Integrable (heat s) := by
  rw [show heat s = (fun t => Real.exp (-(s/2)*t^2)) by ext t; unfold heat; ring_nf]
  exact integrable_exp_neg_mul_sq (by positivity)


end MMSE
