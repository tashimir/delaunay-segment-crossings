-- Axiomatic dependencies of the Delaunay crossing bounds.
import Crossings

open Lean Elab Command

def socgWalkAxioms (env : Environment) (roots : Array Name) : Nat × Nat × Array Name := Id.run do
  let env := env.setExporting false
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut missing : Nat := 0
  let mut stack : Array Name := roots
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    let deps : Array Name :=
      match env.find? c with
      | some (.axiomInfo v) => v.type.getUsedConstants
      | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
      | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
      | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
      | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
      | some (.ctorInfo v) => v.type.getUsedConstants.push v.induct
      | some (.recInfo v) => v.type.getUsedConstants ++ (v.rules.toArray.map (·.rhs)).flatMap (·.getUsedConstants)
      | some (.quotInfo v) => v.type.getUsedConstants
      | none => #[]
    match env.find? c with
    | some (.axiomInfo _) => axioms := axioms.insert c
    | none => missing := missing + 1
    | _ => pure ()
    for d in deps do
      if !visited.contains d then stack := stack.push d
  return (visited.size, missing, axioms.toArray.qsort (·.toString < ·.toString))

#eval show CommandElabM Unit from do
  let env ← getEnv
  let isOwn (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | some m => (`Crossings).isPrefixOf m
      | none => false
    | none => false
  let names : Array Name := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    if isOwn n then acc.push n else acc
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut ownAxioms : Array Name := #[]
  let mut unsafeCount : Nat := 0
  let mut partialCount : Nat := 0
  for n in names do
    match env.find? n with
    | some (.axiomInfo _) => ownAxioms := ownAxioms.push n
    | some ci =>
      if ci.isUnsafe then unsafeCount := unsafeCount + 1
      if ci.isPartial then partialCount := partialCount + 1
    | none => pure ()

  let mut union : Array Name := #[]
  let mut offenders : Array Name := #[]
  for n in names do
    let axs ← Lean.collectAxioms n
    for a in axs do
      if !union.contains a then union := union.push a
    if axs.any (fun a => !allowed.contains a) then offenders := offenders.push n

  let (visited, missing, walked) := socgWalkAxioms env names
  let modules := (env.header.moduleNames.filter (fun m => (`Crossings).isPrefixOf m)).size
  let socg := (names.filter (fun n => (`Crossings.SoCG).isPrefixOf n)).size
  let extra1 := union.filter (fun a => !allowed.contains a)
  let extra2 := walked.filter (fun a => !allowed.contains a)
  logInfo m!"AUDIT_ALL modules={modules} own_constants={names.size} socg_constants={socg}"
  logInfo m!"METHOD1 collectAxioms union={union.qsort (·.toString < ·.toString)} extra={extra1} offenders={offenders.size}"
  logInfo m!"METHOD2 kernel-walk visited_constants={visited} missing_constants={missing} axioms={walked} extra={extra2}"
  logInfo m!"PROJECT own_axiom_decls={ownAxioms} unsafe_constants={unsafeCount} partial_constants={partialCount}"
  if !offenders.isEmpty then
    logInfo m!"OFFENDERS (first 50): {offenders.toList.take 50}"
  unless modules > 0 && socg > 0 && names.size > 0 do
    throwError "No project declarations found"
  unless offenders.isEmpty && extra1.isEmpty && extra2.isEmpty && missing == 0 &&
      ownAxioms.isEmpty && unsafeCount == 0 && partialCount == 0 &&
      (union.all fun a => walked.contains a) && (walked.all fun a => union.contains a) do
    throwError "Unexpected axiom, missing dependency, unsafe declaration, or disagreement between the two audits"
