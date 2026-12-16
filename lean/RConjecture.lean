import RQuestion
import RCommon
import RThree

/-! # A direct contradiction of the separately stated universal assertion -/

open MeasureTheory ProbabilityTheory
open scoped Real

namespace MMSE.Audit

/-- The conditional mean-square errors can agree for every nonnegative
real SNR while both distributional conclusions fail. -/
theorem disproof : ¬ Referee.GaussianChannelConjecture := by
  intro claimed
  obtain ⟨P,hP,hX,hY,hZ,hN,hind,_,_,hx,hy,_,_,h₁,h₂,_,_,h₃,h₄,he⟩ :=
    common_noise_counterexample
  let X := fun ω : (ℝ × ℝ) × ℝ => ω.1.1
  let Y := fun ω : (ℝ × ℝ) × ℝ => ω.1.2
  let Z := fun ω : (ℝ × ℝ) × ℝ => ω.2
  have hc := claimed _ P X Y Z hX hY hZ hx hy h₁ h₂ hN hind
  exact ((hc.mp fun s hs => (he s hs).2.2.1).elim h₃ h₄)

end MMSE.Audit
