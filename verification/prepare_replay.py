#!/usr/bin/env python3
"""Add a project-only replay driver to the pinned, disposable Lean4Lean checkout.

The driver uses the upstream replay routine. No Lean4Lean kernel source is edited.
"""
import hashlib
import json
from pathlib import Path
import sys

if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 verification/prepare_replay.py PATH_TO_LEAN4LEAN")
d = Path(sys.argv[1]).expanduser().resolve()
expected = "58ca991635c0b92516d86f683c910d497efca23d3798a7d2b147e93755d2e9c6"
batteries = "ed250d06b33e67aa5dc5f2cc349a5a35e8b6b390"
src = (d / "Main.lean").read_text(encoding="utf-8")
if hashlib.sha256(src.encode()).hexdigest() != expected:
    raise SystemExit("Unexpected upstream Main.lean. Check the commit in verification/README.md.")
if (d / "Replay.lean").exists():
    raise SystemExit("Use an unmodified disposable checkout with no Replay.lean.")
manifest_path = d / "lake-manifest.json"
manifest = json.loads(manifest_path.read_text())
dep, = manifest['packages']
if dep['name'] != 'batteries':
    raise SystemExit("Unexpected upstream dependency.")
dep["rev"] = dep["inputRev"] = batteries
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
(d / "lean-toolchain").write_text("leanprover/lean4:v4.29.0-rc3\n")
lakefile = d / 'lakefile.toml'
lakefile.write_text(lakefile.read_text().replace('rev = "v4.29.0"', f'rev = "{batteries}"'))

# Keep the upstream code which checks a declaration and its dependencies.
# Change only the selection of roots and the command-line interface.
body = src[:src.index('open private ImportedModule.mk')]
body = body.replace('(decl : Option Name := none)', '(roots : Array Name)')
a = body.index('      match decl with')
b = body.index('      checkPostponedConstructors', a)
body = body[:a] + '      for n in roots do replayConstant n\n' + body[b:]
body += '''
/-- Replay all ordinary declarations of the named modules, including private
proofs. Check each dependency in an initially empty environment with upstream
Lean4Lean.addDecl. The root module must import all the requested modules. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let root :: mods := args | throw (IO.userError "Supply the root and modules")
  let module := root.toName
  let targets := ((root :: mods).map String.toName).toArray
  let (n,m) ← Lean.withImportModules #[module] {} (trustLevel := 0) fun env => do
    let ctx : Context := { newConstants := env.constants.map₁, checkQuot := true }
    let mut counts := Array.replicate targets.size 0
    let mut roots := #[]
    for (name, ci) in ctx.newConstants.toList do
      if let some i := env.getModuleIdxFor? name then
        if let some j := targets.idxOf? env.allImportedModuleNames[i.toNat]! then
          if ci.isUnsafe || ci.isPartial then
            if (toString name).endsWith "._unsafe_rec" then
              IO.println s!"Skipping compiler-generated unsafe runtime code {name}"
              continue
            throw (IO.userError s!"not an ordinary declaration {name}")
          counts := counts.modify j (· + 1)
          roots := roots.push name
    for mod in targets, count in counts do
      if count == 0 && mod != module then
        throw (IO.userError s!"missing {mod}")
      IO.println s!"{mod} {count}"
    if roots.isEmpty then throw (IO.userError "no roots")
    let (n, out) ← replay ctx (.empty module) roots
    for name in roots do
      unless out.constants.contains name do
        throw (IO.userError s!"not replayed {name}")
    return (n, roots.size)
  IO.println s!"Lean4Lean replayed {m} project declarations from an empty environment."
  IO.println s!"Checked {n} declarations including dependencies (counting inductive blocks once)."
  return 0
'''
(d / "Replay.lean").write_text(body)
f = d / 'lakefile.toml'
if 'name = "project_replay"' not in f.read_text():
    f.write_text(f.read_text() + '\n[[lean_exe]]\nname = "project_replay"\nroot = "Replay"\nsupportInterpreter = true\n')
