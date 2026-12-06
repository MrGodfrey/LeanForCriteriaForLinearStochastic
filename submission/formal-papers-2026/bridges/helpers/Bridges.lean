import LinearStochastic.ConeBlocks
import LinearStochastic.HilbertPathSupBound
import LinearStochastic.JointCylinderGeneration
import LinearStochastic.PositiveCone
import LinearStochastic.RealTimeBridge
import MathFin.Foundations.DoobLpMaximalInequality
import Papers.arxiv_2610_14975.LinearStochastic.ConeBlocks
import Papers.arxiv_2610_14975.LinearStochastic.HilbertPathSupBound
import Papers.arxiv_2610_14975.LinearStochastic.JointCylinderGeneration
import Papers.arxiv_2610_14975.LinearStochastic.PositiveCone
import Papers.arxiv_2610_14975.LinearStochastic.RealTimeBridge
import Papers.arxiv_2610_14975.MathFin.Foundations.DoobLpMaximalInequality
import PalomarBridge
import Solution
import Papers.arxiv_2610_14975.Solution
import Papers.arxiv_2610_14975.PalomarBridge
import Lean

/-!
Load the two actual sets of compiled modules together. Construct proof terms
over the entire telescope of each original declaration. At every arbitrary
choice of original instances, transport the specialized proposition in both
directions by the identity, or prove equality for the block-space type alias.
Each resulting closed term and its claimed type must pass Lean.Kernel.check.
No theorem from either library is used as a proof of either implication.
-/
open Lean Meta Elab Command

private def checkClosed (term expected : Expr) : TermElabM Unit := do
  let env ← getEnv
  unless (Kernel.check env {} expected).isOk do
    throwError "claimed certificate type is ill-formed"
  let result := (Kernel.check env {} term).bind fun inferred => Kernel.isDefEq env {} inferred expected
  unless result.toOption == some true do
    throwError "kernel did not validate {term} at {expected}"

private def auditHelper (original candidate : Name) (removed : Nat) (aliasType : Bool) :
    TermElabM Unit := do
  let a ← getConstInfo original
  let b ← getConstInfo candidate
  unless a.levelParams.length == b.levelParams.length do throwError "universe arity differs"
  let levels := a.levelParams.map Level.param
  let ae := mkConst original levels
  let be := mkConst candidate levels
  unless a.type.getForallArity == b.type.getForallArity + 1 do
    throwError "{candidate} has unexpected parameter count"
  forallTelescope a.type fun xs _ => do
    unless removed < xs.size do throwError "parameter is out of bounds"
    let idx := removed
    let newArgs := (xs.extract 0 idx) ++ (xs.extract (idx + 1) xs.size)
    let oldVal := mkAppN ae xs
    let newVal := mkAppN be newArgs
    if aliasType then
      let expected ← mkForallFVars xs (← mkEq oldVal newVal)
      checkClosed (← mkLambdaFVars xs (← mkEqRefl oldVal)) expected
    else
      let left ← inferType oldVal
      let right ← inferType newVal
      for (source, target) in [(left,right),(right,left)] do
        let expected ← mkForallFVars xs (← mkArrow source target)
        let term ← withLocalDeclD `hyp source fun h => mkLambdaFVars (xs.push h) h
        checkClosed term expected
    logInfo m!"{original}: original argument {idx + 1} ({← inferType xs[idx]!}); {
       if aliasType then "kernel-checked carrier equality" else "both identity transports kernel-checked"}"

run_cmd liftTermElabM do
  let p := `Papers.arxiv_2610_14975
  for (n,k,aliasType) in [
    (`LinearStochastic.ConeBlocks.BlockSpace,2,true),
    (`LinearStochastic.ConeBlocks.inject_apply,5,false),
    (`LinearStochastic.ConeBlocks.project_apply,4,false),
    (`LinearStochastic.HilbertPathSupBound.reconstruction,10,false),
    (`LinearStochastic.JointCylinderGeneration.cylinderSigma_eq_coordinates,3,false),
    (`LinearStochastic.PositiveCone.uniformPositive_id,3,false),
    (`LinearStochastic.PositiveCone.uniformPositive_strict,3,false),
    (`LinearStochastic.RealTimeBridge.martingale_real_extension,6,false),
    (`LinearStochastic.RealTimeBridge.past_integral_real,3,false)] do
    auditHelper n (p ++ n) k aliasType
  let m := `MathFin.Foundations.DoobLpMaximalInequality
  let h := `MeasureTheory.holder_apply
  auditHelper (.num (`_private ++ m) 0 ++ h) (.num (`_private ++ p ++ m) 0 ++ p ++ h) 3 false

private def pkg := `Papers.arxiv_2610_14975

private def caseInverse (n : Name) : Name := Id.run do
  for (src, dest) in [(`MeasureTheory.discreteApproxSequenceConst, `MeasureTheory.discreteApproxSequence_const),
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
    (`MathFin.ItoIntegralCLM.trimMeasureT, `MathFin.ItoIntegralCLM.trimMeasure_T),
    (`LinearStochastic.CommonItoCLM.instIsFiniteMeasureNNRealTimeMeasureT, `LinearStochastic.CommonItoCLM.instIsFiniteMeasureNNRealTimeMeasure_T),
    (`LinearStochastic.CommonItoCLM.instIsFiniteMeasureProdNNRealTrimMeasureT, `LinearStochastic.CommonItoCLM.instIsFiniteMeasureProdNNRealTrimMeasure_T),
    (`MathFin.ItoIntegralCLM.instIsFiniteMeasureNNRealTimeMeasureT, `MathFin.ItoIntegralCLM.instIsFiniteMeasureNNRealTimeMeasure_T),
    (`MathFin.ItoIntegralCLM.instIsFiniteMeasureProdNNRealTrimMeasureT, `MathFin.ItoIntegralCLM.instIsFiniteMeasureProdNNRealTrimMeasure_T)] do
    if src.isPrefixOf n then return n.replacePrefix src dest
  return n

private def originalName (n : Name) : Name := Id.run do
  if pkg.isPrefixOf n then return caseInverse (n.replacePrefix pkg .anonymous)
  let pfx := privateHeader ++ pkg
  if pfx.isPrefixOf n then
    if let some (.num p k) := privatePrefix? n then
      let user := (privateToUserName n).replacePrefix pkg .anonymous
      return .num (p.replacePrefix pfx privateHeader) k ++ caseInverse user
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


/-- Compare the complete actual signatures after restoring original project namespaces.
The parameter types of both operators, including the locally defined typeclasses
and the independently specified step processes, are part of this kernel check. -/
private def transportPorted (n : Name) (removed : Option Nat) : TermElabM Unit := do
  let old ← getConstInfo n
  let port ← getConstInfo (pkg ++ n)
  unless old.levelParams.length == port.levelParams.length do throwError "universe arity"
  let migrated := ((renameOnly port.type).run' {}).instantiateLevelParams port.levelParams
    (old.levelParams.map Level.param)
  let env ← getEnv
  unless (Kernel.check env {} migrated).isOk do throwError "invalid relocated signature for {n}"
  if removed.isNone then
    unless (Kernel.isDefEq env {} old.type migrated).toOption == some true do
      throwError "paper signature differs for {n}"
    logInfo m!"{n}: complete final theorem signature kernel-equal after restoring project namespace"
    return
  let idx := removed.get!
  unless old.type.getForallArity == migrated.getForallArity + 1 do throwError "binder count: {n}"
  forallTelescope old.type fun xs oldGoal => do
    let args := xs.extract 0 idx ++ xs.extract (idx + 1) xs.size
    let mut newGoal := migrated
    for arg in args do
      let .forallE _ dom body _ := newGoal | throwError "missing binder in {n}"
      let actual ← inferType arg
      let expected ← mkForallFVars xs (← mkEq actual dom)
      checkClosed (← mkLambdaFVars xs (← mkEqRefl actual)) expected
      newGoal := body.instantiate1 arg
    for (source,target) in [(oldGoal,newGoal),(newGoal,oldGoal)] do
      let expected ← mkForallFVars xs (← mkArrow source target)
      let term ← withLocalDeclD `hyp source fun h => mkLambdaFVars (xs.push h) h
      checkClosed term expected
    logInfo m!"{n}: original argument {idx + 1} ({← inferType xs[idx]!}); all remaining binder domains and both identity transports kernel-checked after namespace relocation"

run_cmd liftTermElabM do
  transportPorted `LinearStochastic.Palomar.reachExact_iff_raw (some 17)
  transportPorted `LinearStochastic.Palomar.reachApprox_iff_raw (some 17)
  transportPorted `LinearStochastic.Palomar.isIto_unique (some 6)
  transportPorted `LinearStochastic.Palomar.ito_unique none
