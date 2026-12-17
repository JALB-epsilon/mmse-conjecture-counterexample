import Export

/- Enumerate every safe local declaration in the combined root. Keep numeric
   components of private names distinct from decimal strings. The exporter
   writes proof objects to stdout. The inventory goes to a separate file. -/
open Lean

def partsOfName : Name → List Json
  | .anonymous => []
  | .str p s => partsOfName p ++ [toJson s]
  | .num p i => partsOfName p ++ [toJson i]

def category : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

def main (args : List String) : IO Unit := do
  let path :: root :: names := args | throw <| IO.userError "need inventory, root and modules"
  initSearchPath (← findSysroot)
  let mods := names.foldl (fun (a : NameSet) s => a.insert s.toName) {}
  let env ← importModules #[{module := root.toName}] {}
  let mut covered : NameSet := {}
  let mut helpers : NameSet := {}
  let mut roots := #[]
  for (n,ci) in env.constants.toList do
    let some k := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[k.toNat]!
    unless mods.contains m do continue
    covered := covered.insert m
    if ci.isUnsafe || ci.isPartial then
      unless ["MMSE.Three.Table.jac._unsafe_rec","MMSE.Three.Table.total._unsafe_rec",
              "MMSE.Three.Table.fill._unsafe_rec","MMSE.Low.Primitive.prim._unsafe_rec"].contains n.toString do
        throw <| IO.userError s!"unexpected runtime declaration {n}"
      helpers := helpers.insert n
      continue
    if category ci == "axiom" || category ci == "quot" then
      throw <| IO.userError s!"unexpected primitive {n}"
    for x in [ci.type,(ci.value? true).getD ci.type] do
      if x.hasMVar || x.hasFVar || x.hasSorry then
        throw <| IO.userError s!"incomplete declaration {n}"
    roots := roots.push (n,m,category ci)
  unless covered.toList.length == names.length && helpers.toList.length == 4 do
    throw <| IO.userError "unexpected module inventory"
  let sorted := roots.qsort (fun a b => Name.lt a.1 b.1)
  let manifest := sorted.map fun (n,m,k) =>
    Json.mkObj [("module",toJson m.toString),("category",toJson k),("components",toJson (partsOfName n))]
  IO.FS.writeFile path ((Json.arr manifest).compress ++ "\n")
  unless (← IO.getEnv "MMSE_LIST_ONLY").isSome do
    M.run env do
      initState env
      dumpMetadata
      for (c,_,_) in sorted do
        modify (fun st => { st with noMDataExprs := {} })
        dumpConstant c
      for (c,_,_) in sorted do
        unless (← get).visitedConstants.contains c do
          throw <| IO.userError s!"unexported {c}"
