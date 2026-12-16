import RConjecture

/-! List the project's public theorem names for lean4export. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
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
  let mut names := #[]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if modules.contains env.allImportedModuleNames[i.toNat]! then
        if ci matches .thmInfo _ then
          unless n.isInternal || isPrivateName n do
            if n.toString.toName == n then
              names := names.push n.toString
            else
              throwError "Cannot round-trip name {n}"
  for nm in names.qsort (· < ·) do IO.println nm
