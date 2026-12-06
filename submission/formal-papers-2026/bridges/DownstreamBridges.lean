import Lean.Environment
import Lean.Util.Path
import Lean.Data.Json
import Lean.PrivateName

open Lean

private def pkg := `Papers.arxiv_2610_14975

private def restorePaperCasing (n : Name) : Name := Id.run do
  for (newName, oldName) in [(`MeasureTheory.discreteApproxSequenceConst, `MeasureTheory.discreteApproxSequence_const),
    (`MeasureTheory.discreteApproxSequenceOf, `MeasureTheory.discreteApproxSequence_of),
    (`LinearStochastic.BrownianGlobalBSDE.changeDriver, `LinearStochastic.BrownianGlobalBSDE.change_driver),
    (`LinearStochastic.BrownianGlobalBSDE.changeFiltration, `LinearStochastic.BrownianGlobalBSDE.change_filtration),
    (`LinearStochastic.CommonBrownianGlobal.changeDriver, `LinearStochastic.CommonBrownianGlobal.change_driver),
    (`LinearStochastic.CommonItoCLM.iocSPT, `LinearStochastic.CommonItoCLM.iocSP_T),
    (`LinearStochastic.CommonItoCLM.itoAssemblyT, `LinearStochastic.CommonItoCLM.itoAssembly_T),
    (`LinearStochastic.CommonItoCLM.itoIntegralCLMT, `LinearStochastic.CommonItoCLM.itoIntegralCLM_T),
    (`LinearStochastic.CommonItoCLM.itoIntegralIsometryT, `LinearStochastic.CommonItoCLM.itoIntegralIsometry_T),
    (`LinearStochastic.CommonItoCLM.simpleAssemblyT, `LinearStochastic.CommonItoCLM.simpleAssembly_T),
    (`LinearStochastic.CommonItoCLM.simpleProcessL2T, `LinearStochastic.CommonItoCLM.simpleProcessL2_T),
    (`LinearStochastic.CommonItoCLM.timeMeasureT, `LinearStochastic.CommonItoCLM.timeMeasure_T),
    (`LinearStochastic.CommonItoCLM.trimMeasureT, `LinearStochastic.CommonItoCLM.trimMeasure_T),
    (`LinearStochastic.RealQEProjectionCorrectness.constantFamilyTable, `LinearStochastic.RealQEProjectionCorrectness.constant_family_table),
    (`LinearStochastic.RealQEProjectionCorrectness.nonzeroFamilyExtension, `LinearStochastic.RealQEProjectionCorrectness.nonzero_family_extension),
    (`LinearStochastic.RealQEProjectionCorrectness.representedTable, `LinearStochastic.RealQEProjectionCorrectness.represented_table),
    (`MathFin.ItoIntegralCLM.iocSPT, `MathFin.ItoIntegralCLM.iocSP_T),
    (`MathFin.ItoIntegralCLM.itoAssemblyT, `MathFin.ItoIntegralCLM.itoAssembly_T),
    (`MathFin.ItoIntegralCLM.itoIntegralCLMT, `MathFin.ItoIntegralCLM.itoIntegralCLM_T),
    (`MathFin.ItoIntegralCLM.simpleAssemblyT, `MathFin.ItoIntegralCLM.simpleAssembly_T),
    (`MathFin.ItoIntegralCLM.simpleProcessL2T, `MathFin.ItoIntegralCLM.simpleProcessL2_T),
    (`MathFin.ItoIntegralCLM.timeMeasureT, `MathFin.ItoIntegralCLM.timeMeasure_T),
    (`MathFin.ItoIntegralCLM.trimMeasureT, `MathFin.ItoIntegralCLM.trimMeasure_T)] do
    if newName.isPrefixOf n then return n.replacePrefix newName oldName
  return n

private def originalName (n : Name) : Name := Id.run do
  if pkg.isPrefixOf n then return restorePaperCasing (n.replacePrefix pkg .anonymous)
  let pfx := privateHeader ++ pkg
  if pfx.isPrefixOf n then
    if let some (.num p k) := privatePrefix? n then
      return .num (p.replacePrefix pfx privateHeader) k ++ restorePaperCasing ((privateToUserName n).replacePrefix pkg .anonymous)
  return n

private partial def renameOnly (e : Expr) : StateM (ExprStructMap Expr) Expr := do
  if let some v := (← get).get? ⟨e⟩ then return v
  let new ← match e with
    | .const n us => pure (.const (originalName n) us)
    | .proj n i b => pure (.proj (originalName n) i (← renameOnly b))
    | .mdata d b => pure (.mdata d (← renameOnly b))
    | .app a b => pure (.app (← renameOnly a) (← renameOnly b))
    | .lam n d b i => pure (.lam n (← renameOnly d) (← renameOnly b) i)
    | .forallE n d b i => pure (.forallE n (← renameOnly d) (← renameOnly b) i)
    | .letE n d v b nd => pure (.letE n (← renameOnly d) (← renameOnly v) (← renameOnly b) nd)
    | _ => pure e
  modify fun s => s.insert ⟨e⟩ new
  return new

/- Extract the complete universe-polymorphic telescope of a compiled declaration.
The intended channel is named ι; distinguish it from the coordinate basis κ. -/
private structure Binder where
  name : Name
  domain : Expr
  mode : BinderInfo
  deriving Inhabited

private partial def telescope : Expr → List Binder
  | .forallE n d b bi => ⟨n,d,bi⟩ :: telescope b
  | _ => []

private def channel? (bs : Array Binder) : Option Nat := Id.run do
  for h : i in [:bs.size] do
    let d := bs[i].domain
    let .const n _ := d.getAppFn | continue
    unless n == `Fintype || n == `Finite do continue
    let .bvar idx := d.getArg! 0 | continue
    if idx < i && bs[i-1-idx]!.name == `ι then return some i
  return none

/-- Construct only by application of the input theorem and passing through every argument.
At the channel binder, use the actual Fintype/Finite conversion on the target instance.
The kernel checks the resulting term against the complete, externally loaded types. -/
private def bridge (src dst : Expr) (omitProbability : Bool := false) : Except String Expr := do
  let left := (telescope src).toArray
  let right := (telescope dst).toArray
  let a := channel? left
  let b := channel? right
  let ordinary := (List.range right.size).filter fun i =>
    some i != b && !(omitProbability && right[i]!.domain.getAppFn.isConstOf `MeasureTheory.IsProbabilityMeasure)
  unless left.size - (if a.isSome then 1 else 0) == ordinary.length do
    throw "incompatible telescopes"
  let mut args := #[]
  let mut ord := 0
  for i in [:left.size] do
    if some i == a then
      let some j := b | throw "cannot obtain a finite index on an arbitrary type"
      let d := right[j]!.domain
      let .const name us := d.getAppFn | throw "invalid channel"
      let conv := if name == `Fintype then `Finite.of_fintype else `Fintype.ofFinite
      let idxType := (d.getArg! 0).liftLooseBVars 0 (right.size-j)
      let levels := if name == `Fintype then us else left[i]!.domain.getAppFn.constLevels!
      args := args.push <| mkApp2 (.const conv levels) idxType (.bvar (right.size-1-j))
    else
      args := args.push (.bvar (right.size-1-ordinary[ord]!))
      ord := ord+1
  let body := mkAppN (.bvar right.size) args
  return .lam `input src (right.foldr (fun v e => .lam v.name v.domain e v.mode) body) .default

private def verify (env : Environment) (src dst : Expr) (omitProbability : Bool := false) : IO Unit := do
  let .ok term := bridge src dst omitProbability | throw (IO.userError "cannot construct bridge")
  let some actual := (Kernel.check env {} term).toOption | throw (IO.userError "ill-typed bridge")
  let required := Expr.forallE `input src dst .default
  unless (Kernel.isDefEq env {} actual required).toOption == some true do
    throw (IO.userError "kernel found a different target type")

/-!
After relocation, `coordinateForward` still supplies the same two proof fields.
The new telescope accepts a proof of finiteness. Supply an actual enumeration via
`Fintype.ofFinite`, checking the adapter's full type before substituting it into
the actual downstream claim types. No other type or term is rewritten except
for the recorded namespace and casing map shared by the entire package.
-/
private def identityTransport (env : Environment) (src dst : Expr) : IO Unit := do
  let proof := Expr.lam `h src (.bvar 0) .default
  let required := Expr.forallE `h src dst .default
  unless (Kernel.check env {} required).isOk do throw (IO.userError "ill-typed implication")
  let ok := (Kernel.check env {} proof).bind fun t => Kernel.isDefEq env {} t required
  unless ok.toOption == some true do throw (IO.userError "claim transports are not identities")

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (IO.userError "provide list of affected claims")
  let names := (← IO.FS.readFile file).splitOn "\n" |>.filter (!·.isEmpty) |>.map String.toName
  let coord := `LinearStochastic.JointUsualBrownianGlobal.coordinateForward
  let modules := (coord :: names).map fun n =>
    if n.getPrefix == `LinearStochastic.UsualNullFeedbackTheorem then
      `LinearStochastic.NullFeedbackTheorem
    else n.getPrefix
  let mods := modules.eraseDups ++ modules.eraseDups.map (pkg ++ ·)
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => { module := m }) {}
  let some a := env.find? coord | throw (IO.userError "missing original coordinate theorem")
  let some b := env.find? (pkg ++ coord) | throw (IO.userError "missing relocated coordinate theorem")
  let dst := ((renameOnly b.type).run' {}).instantiateLevelParams b.levelParams
    (a.levelParams.map Level.param)
  verify env a.type dst
  verify env dst a.type
  let .ok ab := bridge a.type dst | throw (IO.userError "coordinate adapter")
  let coordAdapter := mkApp ab (mkConst coord (a.levelParams.map Level.param))
  let ok := (Kernel.check env {} coordAdapter).bind fun t => Kernel.isDefEq env {} t dst
  unless ok.toOption == some true do throw (IO.userError "ill-typed coordinate adapter")
  for n in names do
    let some x := env.find? n | throw (IO.userError s!"unknown original {n}")
    let some y := env.find? (pkg ++ n) | throw (IO.userError s!"unknown candidate {n}")
    unless x.levelParams.length == y.levelParams.length do throw (IO.userError "universe arity")
    let replacements := y.type.replace fun expr => do
      let .const c us := expr | none
      guard (c == pkg ++ coord)
      return coordAdapter.instantiateLevelParams a.levelParams us
    let ty := ((renameOnly replacements).run' {}).instantiateLevelParams y.levelParams
      (x.levelParams.map Level.param)
    try
      unless (Kernel.check env {} ty).isOk do throw (IO.userError "ill-typed translated claim")
      identityTransport env x.type ty
      identityTransport env ty x.type
      IO.println (Json.mkObj [("name",toJson n),("transports",toJson "both"),
        ("method",toJson "kernel after named relocation and verified coordinate adapter")]).compress
    catch e => throw (IO.userError s!"{n}: {e}")
  return 0
