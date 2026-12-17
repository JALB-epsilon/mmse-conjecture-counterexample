import DensityVerdict
import PublishedVerdict
import CenteredCheck

/-! Inspect kernel dependencies of each proof and the statements in isolation. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let mut lib : NameSet := {}
  for file in ← (System.FilePath.mk "lean").readDir do
    if file.fileName.endsWith ".lean" then
      lib := lib.insert (file.fileName.dropEnd 5).toString.toName
  unless lib.toList.length == 465 do throwError "Library module count"
  let origin := fun (n : Name) => do
    let idx ← env.getModuleIdxFor? n
    env.allImportedModuleNames[idx.toNat]?
  for n in #[`MMSE.countable_counterexample, `MMSE.Audit.common_noise_counterexample] do
    let some c := kernel.find? n | throwError "Missing {n}"
    for k in c.type.getUsedConstants do
      let some md := origin k | throwError "No module for {k}"
      unless #[`Mathlib,`Init].contains md.getRoot do throwError "Nonstandard {k}"
    IO.println s!"Only Init or Mathlib in {n} statement"
  for goal in #[`PublishedQuestion.ConjectureOne, `SourceClaim.Conjecture1, `DensityAudit.witness,
    `DensityAudit.least, `TranslationCheck.published_conjecture_false,
    `TranslationCheck.verdict, `DensityAudit.verified, `MMSE.Audit.disproof] do
    let mut seen : NameSet := {}
    let mut lemmas : NameSet := {}
    let mut mods : NameSet := {}
    let mut axs : NameSet := {}
    let mut queue := #[goal]
    let mut top := #[]
    let mut i := 0
    while i < queue.size do
      let n := queue[i]!
      i := i+1
      if seen.contains n then continue
      seen := seen.insert n
      let some c := kernel.find? n | throwError "No dependency {n}"
      if c.isUnsafe || c.isPartial then throwError "Unsafe or partial {n}"
      if c matches .axiomInfo _ then axs := axs.insert n
      if let some md := origin n then
        if lib.contains md then
          mods := mods.insert md
          lemmas := lemmas.insert n
      for k in c.getUsedConstantsAsSet do
        if n == goal then
          if let some md := origin k then
            if lib.contains md then top := top.push k
        if !seen.contains k then queue := queue.push k
    let expected := #[`propext,`Classical.choice,`Quot.sound]
    unless axs.toList.all (fun n => expected.contains n) do throwError "Unexpected axiom {goal}"
    IO.println s!"Root {goal} reaches {seen.toList.length} declarations, {lemmas.toList.length} project declarations in {mods.toList.length} project modules"
    IO.println s!"Direct project references {top}"
    IO.println s!"Axioms {axs.toList}"
    if #[`PublishedQuestion.ConjectureOne,`SourceClaim.Conjecture1,`DensityAudit.witness,
        `DensityAudit.least].contains goal then
      unless lemmas.toList.isEmpty do throwError "Module leak in {goal}"
    else
      for k in #[`MMSE.Inverse.normalized_failure,`MMSE.Inverse.countable_failure,
          `MMSE.Inverse.Pattern.moving_lower,`MMSE.Inverse.Mellin.asymptotic,
          `MMSE.Inverse.unbounded_synthesis,`MMSE.Inverse.Placement.iterate,
          `MMSE.Inverse.CloudLimit.atom_gap,`MMSE.Inverse.to_zero] do
        unless seen.contains k do throwError "Expected {k} under {goal}"
    if goal == `DensityAudit.verified then
      unless top.contains `MMSE.Inverse.normalized_failure do throwError "Bridge missing"
      for k in #[`MMSE.Audit.decoder_minimum,`MMSE.countable_counterexample,
          `TranslationCheck.verdict, `TranslationCheck.published_conjecture_false] do
        if seen.contains k then throwError "Unexpected dependence on {k}"
    if goal == `TranslationCheck.published_conjecture_false then
      unless top == #[`MMSE.countable_counterexample] do throwError "Unexpected direct dependency"
      IO.println s!"Used project modules {mods.toList}"
