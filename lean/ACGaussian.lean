import ACConvolution

/-! # Gaussian integration of the mixed Taylor coefficients -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Jets

open Low Low.Primitive

variable {F G : ℂ → ℂ → ℂ} {k l n : ℕ} {z : ℂ}


private lemma coeff_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    coeff (fun z => f z - g z) 0 j = coeff f 0 j - coeff g 0 j := by
  simp only [coeff,iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,mul_sub]

variable {U : Set ℂ}

private lemma coeff_prim_succ (H : Region F U) (n j : ℕ) :
    coeff (prim F (n+1)) 0 j =
      (((j+1:ℕ):ℂ)+1) * coeff (prim F n) 0 (j+1+1) - coeff (layer F n) 0 (j+1) := by
  let f := fun z => deriv (prim F n) z - layer F n z
  have hf : AnalyticAt ℂ (deriv (prim F n)) 0 := (H.prim_analytic H.zero n).deriv
  have hg := layer_analytic (H.analytic _ H.zero) n
  have he : (fun z => z * prim F (n+1) z) = fun z => f z - f 0 := by
    funext z
    simpa only [prim,sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z
  have h := coeff_mul_id (H.prim_analytic H.zero (n+1)) j
  rw [he,coeff_sub (show AnalyticAt ℂ f 0 from hf.sub hg) analyticAt_const,
    zero_mul,zero_add] at h
  have hc : coeff (fun _ => f 0) 0 (j+1) = 0 := by simp [coeff,iteratedDeriv_const]
  rw [hc,sub_zero] at h
  rw [← h,coeff_deriv]
  exact coeff_sub hf hg (j+1)

/-- Even Gaussian moment. -/
def gaussian (l : ℕ) : ℂ := ((2*l).factorial:ℂ) / (2^l*l.factorial)

lemma gaussian_succ (l : ℕ) : gaussian (l+1) = (2*(l:ℂ)+1)*gaussian l := by
  have h : (l.factorial:ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  have hl : (l:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  rw [gaussian,gaussian,show 2*(l+1)=2*l+1+1 by omega,Nat.factorial_succ,
    Nat.factorial_succ (2*l),Nat.factorial_succ l,pow_succ]
  push_cast
  field_simp
  ring

def piece (F : ℂ → ℂ → ℂ) (k l : ℕ) :=
  gaussian l * (coeff (layer F k) 0 (2*l) -
    (2*(l:ℂ)+1) * coeff (prim F k) 0 (2*l+1))

lemma piece_zero (F : ℂ → ℂ → ℂ) (l : ℕ) :
    piece F 0 l = gaussian l * coeff (layer F 0) 0 (2*l) := by
  simp [piece,prim,coeff]

lemma piece_end (F : ℂ → ℂ → ℂ) (k : ℕ) :
    piece F k 0 = layer F k 0 - deriv (prim F k) 0 := by
  simp [piece,gaussian,coeff,iteratedDeriv_one]

lemma piece_next (H : Region F U) (k l : ℕ) : piece F (k+1) l =
    gaussian l * coeff (layer F (k+1)) 0 (2*l) + piece F k (l+1) := by
  rw [piece,piece,coeff_prim_succ H,gaussian_succ,show 2*(l+1) = 2*l+1+1 by omega]
  push_cast
  ring

lemma normalized (h : Analytic F) (hk : k ≤ n) :
    (2:ℂ)^n * n.factorial * (gaussian (n-k) * coeff (layer F k) 0 (2*(n-k))) =
      (-1:ℂ)^k * n.choose k * mixed F k (2*(n-k)) := by
  have hp : (2:ℂ)^n = 2^k * 2^(n-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
  have hf : (n.factorial:ℂ) =
      n.choose k * (k.factorial:ℂ) * (n-k).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
  have hg : ((n-k).factorial:ℂ) ≠ 0 := by exact_mod_cast (n-k).factorial_ne_zero
  have hs : (-2:ℂ)^k = (-1:ℂ)^k * 2^k := by rw [← mul_pow]; norm_num
  rw [mixed_coeff h,gaussian,hp,hf,hs]
  field_simp
  ring_nf
  simp



/-- Summing the primitive recursion reproduces the Gaussian moments. -/
lemma integrated_piece (H : Region F U) (hk : k ≤ n) :
    (∑ i ∈ Finset.range (k+1), (-1:ℂ)^i * n.choose i * mixed F i (2*(n-i))) =
    (2:ℂ)^n * n.factorial * piece F k (n-k) := by
  induction k with
  | zero =>
    rw [piece_zero,normalized (H.analytic _ H.zero) hk]
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih (by omega),piece_next H,mul_add,
      normalized (H.analytic _ H.zero) hk,show n-(k+1)+1 = n-k by omega,add_comm]

theorem gaussian_formula (H : Region F U) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (-1:ℂ)^i * n.choose i * mixed F i (2*(n-i))) =
    (2:ℂ)^n * n.factorial * (layer F n 0 - deriv (prim F n) 0) := by
  rw [integrated_piece H (le_refl n),Nat.sub_self,piece_end]


end Jets

end Three

end MMSE
