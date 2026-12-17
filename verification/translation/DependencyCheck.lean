import TranslationAudit

/-!
An additional check on the actual constants used by the new proofs.
Run this file in the reviewed MMSE repository after building the six audit modules.
-/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut lib : NameSet := {}
  for f in ← (System.FilePath.mk "lean").readDir do
    if f.fileName.endsWith ".lean" then
      lib := lib.insert (f.fileName.dropEnd 5).toString.toName
  unless lib.toList.length == 465 do throwError "Unexpected library inventory"
  let origin := fun (n : Name) => do
    let k ← env.getModuleIdxFor? n
    env.allImportedModuleNames[k.toNat]?
  let roots := #[`PublishedQuestion.M, `PublishedQuestion.ConjectureOne,
    `SourceClaim.errors, `SourceClaim.optimum, `SourceClaim.centered,
    `SourceClaim.Conjecture1, `SourceClaim.loss,
    `TranslationCheck.published_conjecture_false, `TranslationCheck.verdict,
    `TranslationCheck.least_error, `TranslationCheck.optimum_eq,
    `TranslationCheck.any_realization, `TranslationCheck.fixed_pair,
    `TranslationCheck.separate_channels, `TranslationCheck.centered_symmetry,
    `TranslationCheck.finite_reference]
  for n in roots do
    let some c := env.find? n | throwError m!"Missing root {n}"
    if c.isUnsafe || c.isPartial then throwError m!"Non-safe root {n}"
    if c.type.hasSorry || c.type.hasMVar || c.type.hasFVar then throwError m!"Bad type {n}"
    let some p := c.value? true | throwError m!"Missing value {n}"
    if p.hasSorry || p.hasMVar || p.hasFVar then throwError m!"Bad proof or definition {n}"
    for k in c.type.getUsedConstants do
      if let some m := origin k then
        if lib.contains m && n != `TranslationCheck.least_error &&
            n != `TranslationCheck.optimum_eq then
          throwError m!"Library term {k} in public statement {n}"
  let some v := env.find? `TranslationCheck.published_conjecture_false |
    throwError "Missing verdict"
  let mut direct := #[]
  for k in v.getUsedConstantsAsSet do
    if let some m := origin k then
      if lib.contains m then direct := direct.push k
  logInfo m!"Direct library declarations used by the conditional-expectation verdict {direct}"
  unless direct == #[`MMSE.countable_counterexample] do
    throwError "The public verdict should depend directly on just the countable witness"
  for (start, tag) in [(roots.extract 0 7, "Two formulations"), (roots, "All audit roots")] do
    let mut seen : NameSet := {}
    let mut todo := start
    let mut i := 0
    let mut axioms := #[]
    let mut projectModules : NameSet := {}
    let kernel := env.toKernelEnv
    while i < todo.size do
      let n := todo[i]!
      i := i+1
      if seen.contains n then continue
      seen := seen.insert n
      let some c := kernel.find? n | throwError m!"Missing dependency {n}"
      if c.isUnsafe || c.isPartial then throwError m!"Non-safe dependency {n}"
      if let some m := origin n then
        if lib.contains m then projectModules := projectModules.insert m
      if c matches .axiomInfo _ then axioms := axioms.push n
      for k in c.getUsedConstantsAsSet do
        unless seen.contains k do todo := todo.push k
    if tag == "Two formulations" && !projectModules.toList.isEmpty then
      throwError m!"A question depends on the MMSE library {projectModules.toList}"
    unless axioms.all (fun n => #[`propext, `Classical.choice, `Quot.sound].contains n) do
      throwError m!"Unexpected axiom {axioms}"
    if tag == "All audit roots" && axioms.size != 3 then throwError "Unexpected axiom set"
    logInfo m!"{tag} visited {seen.toList.length} declarations from {projectModules.toList.length} MMSE modules and other dependencies. Axioms {axioms}"
