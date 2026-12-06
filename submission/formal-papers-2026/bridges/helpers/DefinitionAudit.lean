import PalomarDefinitions
import Papers.arxiv_2610_14975.PalomarDefinitions
import Lean

open Lean Meta Elab Command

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



run_cmd liftTermElabM do
  let env ← getEnv
  for short in [`obstruction,`flag,`stack,`natural,`nulls,`usual,`timeMeasure,`spacetime,
      `Step.eval,`IsIto,`vectorIntegral] do
    let n := `LinearStochastic.Palomar ++ short
    let a ← getConstInfo n
    let b ← getConstInfo (pkg ++ n)
    unless a.levelParams.length == b.levelParams.length do throwError "universe arity: {n}"
    let restore := fun (e : Expr) => ((renameOnly e).run' {}).instantiateLevelParams
      b.levelParams (a.levelParams.map Level.param)
    let some bodyA := a.value? | throwError "missing original body {n}"
    let some bodyB := b.value? | throwError "missing port body {n}"
    let typeMatch := (Kernel.isDefEq env {} a.type (restore b.type)).toOption == some true
    let body := restore bodyB
    let typeCheck := ((Kernel.check env {} body).bind fun t => Kernel.isDefEq env {} t a.type).toOption == some true
    let valueMatch := (Kernel.isDefEq env {} bodyA body).toOption == some true
    logInfo m!"{n}: type-equal={typeMatch}, kernel-typed body={typeCheck}, value-equal={valueMatch}"
    unless typeMatch && typeCheck && valueMatch do throwError "definition differs: {n}"
