import RConjecture
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean` after building the library. The audit
reads the imported environment. The mathematical library does not import
this file. The axiom collection adapts the method in KernelAudit.lean
from bms-gaussian-counterexample. See NOTICE.
-/
open Lean Elab Command

#check MMSE.Audit.common_noise_counterexample
#check MMSE.Audit.normalized_three_site_example
#check MMSE.conjecture_one_false
#check MMSE.countable_counterexample
#check MMSE.analytic_counterexample
#check MMSE.local_counterexample
#check MMSE.countable_counterexample_entropy
#check MMSE.analytic_counterexample_entropy
#check MMSE.finite_reference
#check MMSE.finite_compact_iff
#check MMSE.bounded_transfer
#check MMSE.gaussian_mixture_recovery
#check MMSE.entropy_area
#check MMSE.finite_compact_entropy
#check MMSE.infinite_samples
#check MMSE.finite_two_limits
#check MMSE.bounded_power
#check MMSE.generic_design
#check MMSE.fixed_design
#check MMSE.three_site_generic_channel
#check MMSE.three_site_bad_eight_example
#check MMSE.three_site_sample_example
#check MMSE.three_site_example
#check MMSE.posterior_integral

#print axioms MMSE.Audit.common_noise_counterexample
#print axioms MMSE.Audit.normalized_three_site_example
#print axioms MMSE.conjecture_one_false
#print axioms MMSE.countable_counterexample
#print axioms MMSE.analytic_counterexample
#print axioms MMSE.local_counterexample
#print axioms MMSE.countable_counterexample_entropy
#print axioms MMSE.analytic_counterexample_entropy
#print axioms MMSE.finite_reference
#print axioms MMSE.finite_compact_iff
#print axioms MMSE.bounded_transfer
#print axioms MMSE.gaussian_mixture_recovery
#print axioms MMSE.entropy_area
#print axioms MMSE.finite_compact_entropy
#print axioms MMSE.infinite_samples
#print axioms MMSE.finite_two_limits
#print axioms MMSE.bounded_power
#print axioms MMSE.generic_design
#print axioms MMSE.fixed_design
#print axioms MMSE.three_site_generic_channel
#print axioms MMSE.three_site_bad_eight_example
#print axioms MMSE.three_site_sample_example
#print axioms MMSE.three_site_example
#print axioms MMSE.posterior_integral
#print axioms MMSE.Audit.disproof
#print axioms MMSE.Audit.decoder_minimum
#print axioms MMSE.Audit.unit_variance
#print axioms MMSE.Inverse.normalized_failure
#print axioms MMSE.Inverse.centered_failure
#print axioms MMSE.Inverse.mmse_continuous
#print axioms MMSE.Inverse.recenter_mmse
#print axioms MMSE.Inverse.dilate_mmse
#print axioms MMSE.Inverse.countable_failure
#print axioms MMSE.Inverse.unbounded_synthesis
#print axioms MMSE.Inverse.countable_counterexample_of_synthesis
#print axioms MMSE.Inverse.Placement.countable_of_iteration
#print axioms MMSE.Inverse.inversion
#print axioms MMSE.Inverse.sector_conversion
#print axioms MMSE.Inverse.prepared_bound
#print axioms MMSE.Inverse.synthesis_of_complex
#print axioms MMSE.Inverse.local_approx
#print axioms MMSE.Inverse.local_quadrature
#print axioms MMSE.Inverse.Pattern.complex_batch
#print axioms MMSE.Inverse.Pattern.local_inverse
#print axioms MMSE.Inverse.Pattern.analytic_score
#print axioms MMSE.Inverse.Pattern.moving_lower
#print axioms MMSE.Inverse.Pattern.pair_nonzero
#print axioms MMSE.Inverse.Mellin.asymptotic
#print axioms MMSE.Inverse.exists_pattern
#print axioms MMSE.Heat.mmse_smooth
#print axioms MMSE.Heat.smooth_entire_density
#print axioms MMSE.Heat.congruent_of_smooth
#print axioms MMSE.Inverse.heat_failure
#print axioms MMSE.Heat.close_to_normal
#print axioms MMSE.Heat.common_mass
#print axioms MMSE.Heat.density_lower
#print axioms MMSE.Low.flat_contour
#print axioms MMSE.Low.pole_test
#print axioms MMSE.Low.flat_identity
#print axioms MMSE.Low.Model.compare_radii
#print axioms MMSE.Low.Model.compare_ends
#print axioms MMSE.Low.Model.oriented
#print axioms MMSE.Low.exact_model
#print axioms MMSE.Low.finite_reduction
#print axioms MMSE.Low.finite_flat
#print axioms MMSE.Low.near_zero
#print axioms MMSE.finite_law_resolution
#print axioms MMSE.finite_law_infinite
#print axioms MMSE.uniform_leading
#print axioms MMSE.Horizon.finite_expand
#print axioms MMSE.High.sharp_finite
#print axioms MMSE.Sampling.dim_bad
#print axioms MMSE.Sampling.dim_bad_fixed
#print axioms MMSE.Sampling.simultaneous
#print axioms MMSE.Sampling.fixed
#print axioms MMSE.SamplingLaw.compact_representation
#print axioms MMSE.SamplingLaw.Representation.subset_eq
#print axioms MMSE.SamplingLaw.Representation.flat_global
#print axioms MMSE.SamplingLaw.compact_infinite
#print axioms MMSE.SamplingLaw.compact_flat
#print axioms MMSE.SamplingLaw.Mix.minimum_infinite
#print axioms MMSE.SamplingLaw.Mix.common_infinite
#print axioms MMSE.SamplingLaw.Mix.finite_infinite
#print axioms MMSE.Heat.entropy_deriv
#print axioms MMSE.Heat.entropy_integrable
#print axioms MMSE.Heat.entropy_sub_eq_integral
#print axioms MMSE.Heat.mmse_iff_entropy
#print axioms MMSE.Heat.mmse_infinite_of_entropy
#print axioms MMSE.three_site_order_lower_bound
#print axioms MMSE.three_site_sample_lower_bound
#print axioms MMSE.three_site_generic_threshold
#print axioms MMSE.three_site_bad_eight_open
#print axioms MMSE.Three.Witness.checked
#print axioms MMSE.Three.Witness.eighth

run_cmd do
  let env ← getEnv
  for thm in #[`MMSE.Audit.common_noise_counterexample, `MMSE.Audit.normalized_three_site_example, `MMSE.conjecture_one_false, `MMSE.countable_counterexample, `MMSE.analytic_counterexample, `MMSE.local_counterexample, `MMSE.countable_counterexample_entropy, `MMSE.analytic_counterexample_entropy, `MMSE.finite_reference, `MMSE.finite_compact_iff, `MMSE.bounded_transfer, `MMSE.gaussian_mixture_recovery, `MMSE.entropy_area, `MMSE.finite_compact_entropy, `MMSE.infinite_samples, `MMSE.finite_two_limits, `MMSE.bounded_power, `MMSE.generic_design, `MMSE.fixed_design, `MMSE.three_site_generic_channel, `MMSE.three_site_bad_eight_example, `MMSE.three_site_sample_example, `MMSE.three_site_example, `MMSE.posterior_integral] do
    let ci ← getConstInfo thm
    unless ci matches .thmInfo _ do throwError "{thm} is not a theorem"
    let refs := ci.type.getUsedConstants
    for ref in refs do
      let some i := env.getModuleIdxFor? ref | throwError "Missing source for {ref}"
      let origin := env.allImportedModuleNames[i.toNat]!.getRoot
      unless #[`Init, `Mathlib].contains origin do
        throwError "Unexpected reference {ref} from {origin} in the statement of {thm}"
    logInfo m!"Standard signature {thm} ({refs.size} constants from Init or Mathlib)"
  let localModules : Array Name := #[`ACConvolution, `ACCost, `ACDensity, `ACDeriv, `ACExpansion, `ACExtract,
    `ACGaussian, `ACMixed, `ACOrder, `ACPolynomial, `ACRemainder, `ADAsymptotic,
    `ADBase, `ADChart, `ADConstruct, `ADContract, `ADDivide, `ADEval,
    `ADIntegral, `ADInverse, `ADKernel, `ADLocal, `ADPowers, `ADRegular,
    `ADSystem, `AJLaw, `AJMoments, `AJNodes, `AKArithmetic, `AKChecks,
    `AKContract, `AKCore, `AKFirst, `AKRecurrence, `AKRoot, `AKRows,
    `AKSolution, `AKStamp, `AKTransfer, `AKWitness, `ASeven, `AThree,
    `AXEight, `AXGap, `AXGrid, `AXNine, `AXRealize, `AXRectangle,
    `AXSites, `AXStable, `AYBounds, `AYChecks, `AYContract, `AYEntry,
    `AYIdentify, `AYKernel, `AYProduct, `AYRows, `AYTransfer, `AYWitness,
    `AZBranch, `AZCoords, `AZDesign, `AZEdges, `AZExpansion, `AZKernel,
    `AZLaw, `AZOpen, `AZPowers, `AZRectangle, `AZRegular, `AZSigns,
    `AZSystem, `HBAffine, `HBCuts, `HBFinite, `HBFlux, `HBPartition,
    `HBSetup, `HCAAnalytic, `HCABound, `HCAIntegral, `HCTConclusion, `HCTDecay,
    `HCTFirst, `HCTScale, `HCTWatson, `HFinite, `HKTransform, `HKWave,
    `HPLGaussian, `HPLLeading, `HPLResidual, `HUBasis, `HUDiscrepancy, `HUExpression,
    `HUSites, `HUniform, `HXApprox, `HXEdge, `HXIntervals, `HXLeading,
    `HXQuad, `HXRemote, `HXWave, `MAccuracy, `MAction, `MAggregate,
    `MAnnihilate, `MApprox, `MBase, `MBernstein, `MBinary, `MBinaryID,
    `MBlock, `MBlockMotion, `MBlockRisk, `MBoundaryB, `MCancel, `MCanonical,
    `MCenter, `MChains, `MCommon, `MConvex, `MCosine, `MCut,
    `MDelta, `MDistance, `MDoubling, `MEdgeData, `MEdges, `MEndpoint,
    `MEstimate, `MExponent, `MExtend, `MExtremal, `MFiniteLaw, `MFiniteSpectrum,
    `MFirstMismatch, `MFirstScale, `MFrequency, `MGaussMoments, `MGeneric, `MGrid,
    `MGuard, `MHarmonic, `MHeatSum, `MHeatTest, `MIdentification, `MIdentificationB,
    `MIncrement, `MInterior, `MIntervals, `MIsolated, `MIsolatedA, `MJensen,
    `MJoint, `MJump, `MKernel, `MLabels, `MLeading, `MLinkMatch,
    `MLinks, `MLocal, `MLocalHeat, `MLogMoments, `MLower, `MMinimum,
    `MOneSided, `MPartition, `MPeano, `MPolynomial, `MPolynomialWindow, `MPosterior,
    `MPrecision, `MPrimitive, `MProduct, `MProgression, `MRate, `MRatios,
    `MReconstruction, `MRemote, `MReposition, `MResidual, `MResolution, `MResolutionA,
    `MRunRisk, `MRuns, `MSamples, `MSeparated, `MSeparatedBlocks, `MSharp,
    `MShift, `MShort, `MSites, `MSix, `MSpectrum, `MStrip,
    `MTelescope, `MTest, `MThreshold, `MTransform, `MTransport, `MTrim,
    `MTriple, `MTwo, `MUnboundedA, `MWarmLimit, `MWaveDelta, `MWiden,
    `MWindow, `MZero, `NBase, `NCControl, `NCFormula, `NCFunctional,
    `NCRepresentation, `NClass, `NCompact, `NConjecture, `NDDecoder, `NDDimension,
    `NDLower, `NDUpper, `NFBound, `NFHolomorphic, `NFIdentity, `NFMaximum,
    `NFTruncated, `NHeatFailure, `NHeatPublic, `NMBase, `NMBounds, `NMCoefficients,
    `NMComparison, `NMFormula, `NMGuard, `NMKernel, `NMLead, `NMPosterior,
    `NMRepresentation, `NMixturePublic, `NNegation, `NPublic, `NRIdentification, `NRMinimum,
    `NRMixture, `NRResidual, `NRVariance, `NTransfer, `NWAnalytic, `NWEq,
    `NWSymmetric, `NWTail, `RCommon, `RConjecture, `RDecision, `RQuestion,
    `RThree, `SCProjection, `SPAlgebra, `SPControl, `SPIntegral, `SPSetup,
    `SPSmooth, `SSChart, `SSDimension, `SSDiscrete, `SSSamples, `UACompare,
    `UALogistic, `UAModel, `UAOrigin, `UASites, `UAWindow, `UBContour,
    `UBHigh, `UBJunction, `UBLocal, `UBLower, `UBModel, `UBScore,
    `UBTilt, `UBWeight, `UCLimit, `UCLogistic, `UCMajorant, `UCMellin,
    `UCNonzero, `UCPacket, `UCScaling, `UCSmall, `UCWeight, `UCenter,
    `UContinuity, `UCounterexample, `UDAnalytic, `UDBasic, `UDGuard, `UDMean,
    `UDReal, `UDRisk, `UDSetup, `UDStrip, `UDTail, `UDisproof,
    `UECancel, `UECauchy, `UEEstimate, `UEGauss, `UEMatch, `UESetup,
    `UEVariation, `UFAngle, `UFConversion, `UFInversion, `UFSetup, `UFStrip,
    `UFTransform, `UGAffine, `UGAggregate, `UGIteration, `UGProfile, `UGRates,
    `UGRows, `UGSetup, `UGStage, `UGStep, `UHeat, `UICounterexample,
    `UIInteraction, `UIPoint, `UIRates, `UISeed, `UJApprox, `UJBox,
    `UJContour, `UJDecay, `UJDiff, `UJDisk, `UJExpo, `UJFar,
    `UJJets, `UJLimit, `UJLog, `UJLoss, `UJMove, `UJNormal,
    `UJPath, `UJPhase, `UJPole, `UJRay, `UJScale, `UJSegment,
    `UJSetup, `UJShape, `UJWeights, `ULMeasure, `ULRisk, `ULSequence,
    `ULWeights, `UMAsymptotic, `UMBase, `UMBounds, `UMCost, `UMFrame,
    `UMFubini, `UMHorizontal, `UMKernel, `UMLower, `UMRect, `UMResidue,
    `UMSetup, `UMShift, `UNormalized, `UPProfile, `UPRegular, `UPScale,
    `UPSetup, `UPUniform, `UQMoment, `UQSeries, `UQuadrature, `UScale,
    `USetup, `UTCompact, `UTGaussian, `UTGrid, `UTInverse, `UTKernel,
    `UTMoving, `UTSetup, `UTTail, `UTWindow, `UVAdjust, `UVNodes,
    `UVOrdinary, `UVPattern, `UWDecay, `UWEnvelope, `UWPrepared, `UYBatch,
    `UYFit, `UYLocal, `UYPair, `UYSetup, `UYSingle, `UYSum,
    `UZBatch, `UZCloud, `UZCut, `UZSetup, `UZSpectrum, `UZSynthesis,
    `VABase, `VADensity, `VAInvariant, `VAKernel, `VARegular, `VEConversion,
    `VEEnergy, `VEEntropy, `VEEquality, `VEInformation, `VEPath, `VEResidual,
    `VESetup, `VESlope, `VHChannel, `VHFactor, `VHIdentity, `VTLower,
    `ZCContour, `ZCDetect, `ZCMoments, `ZCOuter, `ZCPole, `ZCTaylor,
    `ZCompact, `ZData, `ZEqual, `ZFast, `ZFinite, `ZGCenter,
    `ZGCircle, `ZGCost, `ZGEndpoints, `ZGLimit, `ZGPole, `ZGReduction,
    `ZMixed, `ZOrient, `ZOutside, `ZPCoeff, `ZPContour, `ZPFlat,
    `ZPLeading, `ZPPropagation, `ZPRecurrence, `ZPRows, `ZPShell, `ZPTaylor,
    `ZQuotient, `ZRigidity, `ZSetup]
  let modules := env.allImportedModuleNames.filter (fun m => localModules.contains m)
  let mut decls := #[]
  let mut thms := 0
  let mut counts := Array.replicate modules.size 0
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.allImportedModuleNames[i.toNat]!
      if localModules.contains m then
        if ci matches .axiomInfo _ then throwError "Project axiom {n}"
        if ci matches .thmInfo _ then thms := thms + 1
        counts := counts.modify (modules.idxOf m) (· + 1)
        decls := decls.push n
  for m in modules, c in counts do
    if c == 0 then throwError "Empty module {m}"
    logInfo m!"Module {m} {c}"
  let (_, state) := ((decls.forM CollectAxioms.collect).run env).run {}
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected transitive axiom {a}"
  logInfo m!"Checked {decls.size} declarations ({thms} theorem constants) in {modules.size} modules"
  logInfo m!"Transitive axioms {state.axioms}"
