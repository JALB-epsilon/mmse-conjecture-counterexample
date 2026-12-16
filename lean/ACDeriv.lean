import ACOrder

/-! # Mixed derivatives at the expansion point -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Jets

open Low Low.Primitive

variable {F G : ℂ → ℂ → ℂ} {k l n : ℕ} {z : ℂ}


def diffS (F : ℂ → ℂ → ℂ) (k : ℕ) (z : ℂ) := iteratedDeriv k (fun s => F s z) 0

/-- The factor removes the minus one half in derivatives of the Gaussian tilt. -/
def mixed (F : ℂ → ℂ → ℂ) (k l : ℕ) :=
  (-2:ℂ)^k * iteratedDeriv l (diffS F k) 0

abbrev Analytic (F : ℂ → ℂ → ℂ) :=
  AnalyticAt ℂ (Function.uncurry F) (0,0)

lemma diffS_layer (F : ℂ → ℂ → ℂ) (k : ℕ) :
    diffS F k = fun z => k.factorial * layer F k z := by
  funext z
  have h : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [diffS,layer,coeff,mul_inv_cancel_left₀ h]

lemma diffS_analytic (h : Analytic F) (k : ℕ) : AnalyticAt ℂ (diffS F k) 0 := by
  rw [diffS_layer]
  exact analyticAt_const.mul (layer_analytic h k)

lemma mixed_coeff (h : Analytic F) (k l : ℕ) :
    mixed F k l = (-2:ℂ)^k * k.factorial * l.factorial * coeff (layer F k) 0 l := by
  have hn : (l.factorial:ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  rw [mixed,diffS_layer,iteratedDeriv_const_mul _ (layer_analytic h k).contDiffAt,coeff]
  field_simp

lemma restrictS (h : AnalyticAt ℂ (Function.uncurry F) (0,z)) :
    AnalyticAt ℂ (fun s => F s z) 0 :=
  h.comp' (f:=fun s => (s,z)) (analyticAt_id.prod analyticAt_const)

lemma analytic_near (h : Analytic F) :
    ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ (fun s => F s z) 0 := by
  have ht : Tendsto (fun z : ℂ => ((0:ℂ),z)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
  exact restrictS hz

lemma mixed_congr (h : Function.uncurry F =ᶠ[𝓝 (0,0)] Function.uncurry G)
    (k l : ℕ) : mixed F k l = mixed G k l := by
  have hs : diffS F k =ᶠ[𝓝 0] diffS G k := by
    have ht : Tendsto (Prod.swap : ℂ × ℂ → ℂ × ℂ) (𝓝 (0,0)) (𝓝 (0,0)) :=
      continuous_swap.continuousAt
    have hh := ht.eventually h
    rw [nhds_prod_eq] at hh
    filter_upwards [hh.curry] with z hz
    exact EventuallyEq.iteratedDeriv_eq k hz
  rw [mixed,mixed,hs.iteratedDeriv_eq l]

lemma mixed_sub (hf : Analytic F) (hg : Analytic G) (k l : ℕ) :
    mixed (fun s z => F s z - G s z) k l = mixed F k l - mixed G k l := by
  have he : diffS (fun s z => F s z - G s z) k =ᶠ[𝓝 0]
      fun z => diffS F k z - diffS G k z := by
    filter_upwards [analytic_near hf,analytic_near hg] with z h₁ h₂
    exact iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt
  rw [mixed,he.iteratedDeriv_eq,iteratedDeriv_fun_sub (diffS_analytic hf k).contDiffAt
    (diffS_analytic hg k).contDiffAt,mul_sub]
  rfl

lemma mixed_mul (hf : Analytic F) (hg : Analytic G) (k l : ℕ) :
    mixed (fun s z => F s z * G s z) k l =
      ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (l+1),
        (k.choose i:ℂ) * l.choose j * (mixed F i j * mixed G (k-i) (l-j)) := by
  have he : diffS (fun s z => F s z * G s z) k =ᶠ[𝓝 0] fun z =>
      ∑ i ∈ Finset.range (k+1), (k.choose i:ℂ) * (diffS F i z * diffS G (k-i) z) := by
    filter_upwards [analytic_near hf,analytic_near hg] with z h₁ h₂
    simp only [diffS,iteratedDeriv_fun_mul h₁.contDiffAt h₂.contDiffAt,mul_assoc]
  have hi (i : ℕ) : AnalyticAt ℂ (fun z => diffS F i z * diffS G (k-i) z) 0 :=
    (diffS_analytic hf _).mul (diffS_analytic hg _)
  rw [mixed,he.iteratedDeriv_eq,iteratedDeriv_fun_sum
    (f:=fun i z => (k.choose i:ℂ) * (diffS F i z * diffS G (k-i) z))
    (fun i _ => (analyticAt_const.mul (hi i)).contDiffAt),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [iteratedDeriv_const_mul _ (hi i).contDiffAt,
    iteratedDeriv_fun_mul (diffS_analytic hf _).contDiffAt (diffS_analytic hg _).contDiffAt,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hpow : (-2:ℂ)^k = (-2:ℂ)^i * (-2:ℂ)^(k-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))]
  rw [hpow,mixed,mixed]
  ring


end Jets

end Three

end MMSE
