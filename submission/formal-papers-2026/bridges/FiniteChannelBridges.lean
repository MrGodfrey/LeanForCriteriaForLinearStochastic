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

/-- Weaken the all-index helper's statement only to its original finite-channel domain.
The unchanged hypotheses and conclusion are checked definitionally after the binder insertion. -/
private def bindAt (e : Expr) (i : Nat) (c : Binder) : Except String Expr := do
  if i == 0 then return .forallE c.name c.domain (e.liftLooseBVars 0 1) c.mode
  let .forallE n d b bi := e | throw "bad insertion point"
  return .forallE n d (← bindAt b (i-1) c) bi

def main (args : List String) : IO UInt32 := do
  let file :: flags := args | throw (IO.userError "need a declaration list")
  let renamed := flags == ["--rename-namespace"]
  unless flags.isEmpty || renamed do throw (IO.userError "unknown flag")
  let rows := (← IO.FS.readFile file).splitOn "\n" |>.filter (!·.isEmpty)
  let mods := rows.map fun r => r.toName.getPrefix
  initSearchPath (← findSysroot)
  let both := mods.eraseDups ++ (mods.eraseDups.map (pkg ++ ·))
  let env ← importModules (both.toArray.map fun m => { module := m }) {}
  for n in rows do
    let name := n.toName
    let some old := env.find? name | throw (IO.userError n)
    let some port := env.find? (pkg ++ name) | throw (IO.userError n)
    unless old.levelParams.length == port.levelParams.length do throw (IO.userError "universe arity")
    let portType := if renamed then (renameOnly port.type).run' {} else port.type
    let dst := portType.instantiateLevelParams port.levelParams
      (old.levelParams.map Level.param)
    unless (Kernel.check env {} dst).isOk do throw (IO.userError s!"ill-typed relocated {n}")
    let os := (telescope old.type).toArray
    let ns := (telescope dst).toArray
    let some i := channel? os | throw (IO.userError s!"missing Fintype index {n}")
    try
      if let some j := channel? ns then
        unless os[i]!.domain.getAppFn.constName! == `Fintype &&
          ns[j]!.domain.getAppFn.constName! == `Finite do throw (IO.userError "wrong channel class")
        try verify env old.type dst catch e => throw (IO.userError s!"original→package: {e}")
        try verify env dst old.type catch e => throw (IO.userError s!"package→original: {e}")
        IO.println (Json.mkObj [("name",toJson n),("from_index",toJson i),("to_index",toJson j),
          ("original_to_package",toJson true),("package_to_original",toJson true)]).compress
      else
        unless name == `LinearStochastic.UsualVersionFiltration.usual_eq_of_ae do
          throw (IO.userError "unexpected generalization")
        let some prob := os.findIdx? (·.domain.getAppFn.isConstOf `MeasureTheory.IsProbabilityMeasure)
          | throw (IO.userError "original probability measure premise missing")
        unless prob > i && !(ns.any (·.domain.getAppFn.isConstOf `MeasureTheory.IsProbabilityMeasure)) do
          throw (IO.userError "unexpected premise list")
        verify env dst old.type true
        let .ok withFinite := bindAt dst i os[i]! | throw (IO.userError "cannot restrict channel")
        let .ok restricted := bindAt withFinite prob os[prob]! | throw (IO.userError "cannot restrict measure")
        unless (Kernel.isDefEq env {} old.type restricted).toOption == some true do
          throw (IO.userError "specialization does not recover original")
        IO.println (Json.mkObj [("name",toJson n),("arbitrary_indices",toJson true),("arbitrary_complete_measure",toJson true),
          ("specializes_to_original",toJson true),("original_domain_kernel_defeq",toJson true)]).compress
    catch e => throw (IO.userError s!"{n}: {e}")
  return 0
