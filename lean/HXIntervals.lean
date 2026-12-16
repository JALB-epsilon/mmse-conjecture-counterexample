import HXRemote

/-! # Expansions on the exterior rays and the two halves of a gap -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Horizon

variable {a b c d h B C D H L T s t r x y : ℝ} {m n k j : ℕ} {f g u v : ℝ → ℝ}
  {S : Finset ℝ} {A : ℝ → ℝ → ℝ}

def cap : ℝ := 1+4*√(2*π)

lemma cap_one : 1 ≤ cap := le_add_of_nonneg_right (by positivity)
lemma cap_ge (m : ℕ) : 4*√(2*π) ≤ cap^(m+1) :=
  (show 4*√(2*π) ≤ cap from le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ cap_one (Nat.succ_ne_zero _))

theorem tails : TailExpansion := by
  intro S w u v H a δ hH ha hδ hw hu hv
  let P : Cell := ⟨Ioi 0,S,w,u,v,1,0,hw,le_rfl⟩
  let G := fun (k : ℕ) (X b : ℝ) => k*δ ≤ X ∧ 0 ≤ b
  have h : Expand (P.value H a 0) := by
    refine P.recursive_expansion (G:=G) hδ cap_one (by simpa only [G,Nat.cast_zero,zero_mul] using And.intro hH ha) ?_ ?_ ?_
    · intro k X b h i hi
      obtain ⟨hX,hb⟩ := h
      change ((k+1:ℕ):ℝ)*δ ≤ X+v i ∧ 0 ≤ b+u i
      push_cast
      rw [add_mul,one_mul]
      exact ⟨add_le_add hX (hv i hi),add_nonneg hb (hu i hi)⟩
    · intro m k _ X b h
      obtain ⟨hX,hb⟩ := h
      have ht := ray_zero ((mul_nonneg (Nat.cast_nonneg k) hδ.le).trans hX) hb (m*δ)
      refine (ht.mono le_rfl (show √(2*π)/2 ≤ cap^(m+1) by
        linarith [cap_ge m,Real.sqrt_nonneg (2*π)])).congr ?_
      intro s _
      simp [Cell.base,binom,edge,P]
    intro m X b h
    obtain ⟨hX,hb⟩ := h
    have ht := P.finish (H:=X) (T:=m*δ) (a:=b)
      (ray_zero (sub_nonneg.mpr hX) hb 0) (by positivity) m
    exact ht.mono le_rfl (by linarith [cap_ge m,Real.sqrt_nonneg (2*π)])
  refine h.congr (fun s _ => ?_)
  simp [P,Cell.value,Cell.fee,binom,Cell.denom,edge,Q,quad]

lemma cutoff (hD : 0 ≤ D) (h : -(k+1:ℝ)*D ≤ a)
    (hk : k < m) {J : ℕ} (hJ : 1+D ≤ J*d) :
    (m+1:ℝ) ≤ a + ((J*(m+1):ℕ):ℝ)*d := by
  have hkm : (k:ℝ)+1 ≤ m+1 := by exact_mod_cast Nat.add_le_add_right hk.le 1
  have hh := mul_le_mul_of_nonneg_right hJ (show 0 ≤ (m:ℝ)+1 by positivity)
  have hh' := mul_le_mul_of_nonneg_right hkm hD
  push_cast
  nlinarith

lemma edge_cost (hr : 0 ≤ r) (hk : k < m) (J : ℕ) :
    (1+r)^(k+1+J*(m+1))*(2*√(2*π)) ≤ (cap*(1+r)^(J+1))^(m+1) := by
  rw [mul_pow,←pow_mul,mul_comm (cap^_)]
  have he : k+1+J*(m+1) ≤ (J+1)*(m+1) := by rw [add_mul,one_mul]; omega
  exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right hr) he)
    (by linarith [cap_ge m,Real.sqrt_nonneg (2*π)]) (by positivity) (by positivity)

theorem halves : HalfExpansion := by
  intro S w u v d r H a L δ hd hr hL hδ hw hv hH
  let P : Cell := ⟨Ioc 0 L,S,w,u,v,d,r,hw,hr⟩
  let D := |a| + ∑ i ∈ S, |u i|
  have hsum : 0 ≤ ∑ i ∈ S, |u i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) hsum
  obtain ⟨J,hj⟩ := exists_nat_gt ((1+D)/d)
  have hJ := ((div_lt_iff₀ hd).mp hj).le
  let C := cap*(1+r)^(J+1)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le cap_one
    (one_le_pow₀ (le_add_of_nonneg_right hr))
  let G := fun (k : ℕ) (X b : ℝ) =>
    (-(k+1:ℝ)*D ≤ b) ∧ ∀ y ∈ Icc 0 L, k*δ ≤ quad X b y
  have h0 : G 0 H a := by
    simp only [G,Nat.cast_zero,zero_add,neg_one_mul,zero_mul]
    exact ⟨by dsimp [D];linarith [neg_abs_le a],hH⟩
  have h : Expand (P.value H a 0) := by
    refine P.recursive_expansion (G:=G) (lt_min hδ hL) hC h0 ?_ ?_ ?_
    · intro k X b h i hi
      obtain ⟨hb,hX⟩ := h
      have hbound : |u i| ≤ D := (Finset.single_le_sum (f:=fun i => |u i|)
        (fun _ _ => abs_nonneg _) hi).trans (le_add_of_nonneg_left (abs_nonneg a))
      change -(((k+1:ℕ):ℝ)+1)*D ≤ b+u i ∧
        ∀ y ∈ Icc 0 L, ((k+1:ℕ):ℝ)*δ ≤ quad (X+v i) (b+u i) y
      push_cast
      constructor
      · linarith [neg_abs_le (u i)]
      intro y hy
      have hq := hX y hy
      unfold quad at hq ⊢
      linarith [hv i hi y hy]
    · intro m k hk X b h
      obtain ⟨hb,hX⟩ := h
      have h1 : (m:ℝ)*min δ L ≤ (m+1:ℝ)*L :=
        mul_le_mul (by linarith) (min_le_right _ _) (le_min hδ.le hL.le) (by positivity)
      have h2 (y : ℝ) (hy : y ∈ Icc 0 L) : 0 ≤ quad X b y :=
        (mul_nonneg (Nat.cast_nonneg k) hδ.le).trans (hX y hy)
      exact (window_approx hr hd hL.le (by positivity) h1 h2
        (cutoff hD hb hk hJ) (k+1)).mono le_rfl (edge_cost hr hk J)
    intro m X b h
    have h2 (y : ℝ) (hy : y ∈ Icc 0 L) : 0 ≤ quad (X-m*min δ L) b y := by
      have hx := (mul_le_mul_of_nonneg_left (min_le_left δ L)
        (Nat.cast_nonneg m)).trans (h.2 y hy)
      unfold quad at hx ⊢
      linarith
    have hc : cap ≤ C := le_mul_of_one_le_right (zero_le_one.trans cap_one)
      (one_le_pow₀ (le_add_of_nonneg_right hr))
    have hb := (cap_ge m).trans (pow_le_pow_left₀ (zero_le_one.trans cap_one) hc _)
    exact (P.finish (H:=X) (T:=m*min δ L) (a:=b) (quad_approx hL.le h2 0)
      (by positivity) m).mono le_rfl (by linarith)
  refine h.congr (fun s _ => ?_)
  have he (y : ℝ) : -d*(s*y) = -s*d*y := by ring
  simp only [Cell.value,Cell.fee,binom,pow_zero,div_one,Cell.denom,P,edge,Q,quad,he]
end Horizon

end MMSE
