import PublishedVerdict
import CenteredCheck

/-! The two formulations share the same verified construction.

This import root prints the proof obligations and their axiom sets. -/

#print PublishedQuestion.M
#print PublishedQuestion.ConjectureOne
#print SourceClaim.errors
#print SourceClaim.optimum
#print SourceClaim.centered
#print SourceClaim.Conjecture1
#print SourceClaim.loss
#check TranslationCheck.published_conjecture_false
#check TranslationCheck.any_realization
#check TranslationCheck.fixed_pair
#check TranslationCheck.separate_channels
#check TranslationCheck.centered_symmetry
#check TranslationCheck.finite_reference
#check TranslationCheck.verdict
#print axioms TranslationCheck.published_conjecture_false
#print axioms TranslationCheck.least_error
#print axioms TranslationCheck.optimum_eq
#print axioms TranslationCheck.any_realization
#print axioms TranslationCheck.fixed_pair
#print axioms TranslationCheck.separate_channels
#print axioms TranslationCheck.centered_symmetry
#print axioms TranslationCheck.finite_reference
#print axioms TranslationCheck.verdict
