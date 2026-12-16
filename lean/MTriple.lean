import MProduct

/-! # Exact interaction of two consecutive gaps and the balanced limit -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r P Q W : ℝ}
  {m n i j k : ℕ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C h q p : ℝ} {e f : ℝ × ℝ}


def tripleHeat (w : ℝ → ℝ) (l x r s t : ℝ) :=
  K 0 0 t * interaction (x-l) (r-x)
    (scaledScore w x l (l+r-x) t s) (scaledScore w x r (l+r-x) t s)

lemma score_pos (hp : 0 < w x) (s y : ℝ) : 0 < scores w s y x :=
  mul_pos hp (K_pos _ _ _)

lemma triple_measurable (w : ℝ → ℝ) (l x r s : ℝ) : Measurable (tripleHeat w l x r s) := by
  unfold tripleHeat interaction scaledScore scores K
  fun_prop

lemma triple_bound (H : Inside {x} w l r) (s t : ℝ) :
    ‖tripleHeat w l x r s t‖ ≤ K 0 0 t*(r-l)^2 := by
  have hp := H.hw _ (Finset.mem_singleton_self _)
  have hl := H.hl _ (Finset.mem_singleton_self _)
  have hr := H.hr _ (Finset.mem_singleton_self _)
  rw [tripleHeat,Real.norm_eq_abs,abs_mul,abs_of_pos (K_pos _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (K_pos _ _ _).le
  rw [show r-l = (x-l)+(r-x) by ring]
  exact interaction_bound (by linarith) (by linarith)
    (div_nonneg (score_pos H.hp _ _).le (score_pos hp _ _).le)
    (div_nonneg (score_pos H.hq _ _).le (score_pos hp _ _).le)

lemma triple_identity (H : Inside {x} w l r) (hs : 0 ≤ s) (t : ℝ) :
    Real.exp (s*((x-l)*(r-x))) * diff {x} (scores w s (t+√s*(l+r-x))) l r =
      w l*w r/w x * tripleHeat w l x r s t := by
  let y := t+√s*(l+r-x)
  have h := H.scored s y
  have hw := score_pos (H.hw _ (Finset.mem_singleton_self _)) s y
  have he : center {x} (scores w s y) = x := by
    rw [center,Finset.sum_singleton,Finset.sum_singleton,mul_div_cancel_left₀ _ hw.ne']
  have hk : K s (l+r-x) y = K 0 0 t := by simp [K_eq,y]
  change Real.exp _ * diff {x} (scores w s y) l r = _
  rw [h.collapse (Finset.singleton_nonempty _),he,Finset.sum_singleton,score_product hs,
    hk,neg_mul,Real.exp_neg]
  rw [tripleHeat,scaledScore,scaledScore]
  dsimp only [y]
  field_simp

theorem triple_formula (H : Inside {x} w l r) (hs : 0 ≤ s) :
    Real.exp (s*((x-l)*(r-x)))*increment {x} w l r s =
      w l*w r/w x * ∫ t, tripleHeat w l x r s t := by
  rw [←H.diff_integral,←integral_add_right_eq_self _ (√s*(l+r-x)),
    ←integral_const_mul,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (triple_identity H hs))

def BalancedGaps (a b : ℝ) := a < 2*b ∧ b < 2*a

lemma balanced_pointwise (H : Inside {x} w l r) (hb : BalancedGaps (x-l) (r-x)) (t : ℝ) :
    Tendsto (fun s => tripleHeat w l x r s t) atTop (𝓝 (K 0 0 t*(2*(x-l)*(r-x)))) := by
  have hl := H.hl _ (Finset.mem_singleton_self _)
  have hr := H.hr _ (Finset.mem_singleton_self _)
  have h1 := scaledScore_limit
    (show (l-x)*(l+r-x-(l+x)/2) < 0 from mul_neg_of_neg_of_pos
      (by linarith) (by linarith [hb.1])) w t
  have h2 := scaledScore_limit
    (show (r-x)*(l+r-x-(r+x)/2) < 0 from mul_neg_of_pos_of_neg
      (by linarith) (by linarith [hb.2])) w t
  have ht := ((interaction_cont (x-l) (r-x)).tendsto.comp (h1.prodMk_nhds h2)).const_mul (K 0 0 t)
  simpa [Function.comp_def,interaction,tripleHeat] using ht

theorem triple_limit (H : Inside {x} w l r) (hb : BalancedGaps (x-l) (r-x)) :
    Tendsto (fun s => Real.exp (s*((x-l)*(r-x)))*increment {x} w l r s) atTop
      (𝓝 (w l*w r/w x*(2*(x-l)*(r-x)))) := by
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F:=tripleHeat w l x r) (f:=fun t => K 0 0 t*(2*(x-l)*(r-x)))
    (fun t => K 0 0 t*(r-l)^2)
    (Eventually.of_forall fun s => (triple_measurable _ _ _ _ _).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ (triple_bound H s))
    ((K_int _ _).mul_const _) (ae_of_all _ (balanced_pointwise H hb))
  rw [integral_mul_const,K_integral,one_mul] at ht
  exact (ht.const_mul _).congr' ((eventually_ge_atTop 0).mono fun _ hs =>
    (triple_formula H hs).symm)


end MMSE
