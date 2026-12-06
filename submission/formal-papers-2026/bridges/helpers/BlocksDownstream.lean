import LinearStochastic.LMIFeedback
import Papers.arxiv_2610_14975.LinearStochastic.LMIFeedback
import Lean

open Lean Meta Elab Command

private def checkClosed (term expected : Expr) : TermElabM Unit := do
  let env ← getEnv
  unless (Kernel.check env {} expected).isOk do
    throwError "claimed certificate type is ill-formed"
  let result := (Kernel.check env {} term).bind fun inferred => Kernel.isDefEq env {} inferred expected
  unless result.toOption == some true do
    throwError "kernel did not validate {term} at {expected}"



private def inspectPair (suffix : Name) (removed : Option Nat) : TermElabM Unit := do
  let n := `LinearStochastic.LMIFeedback ++ suffix
  let old ← getConstInfo n
  let port ← getConstInfo (`Papers.arxiv_2610_14975 ++ n)
  let levels := old.levelParams.map Level.param
  unless old.levelParams.length == port.levelParams.length do throwError "universe arity for {n}"
  let actual := port.type.instantiateLevelParams port.levelParams levels
  let o := mkConst old.name levels
  let p := mkConst port.name levels
  forallTelescope old.type fun xs _ => do
    let args := match removed with
      | some i => xs.extract 0 i ++ xs.extract (i+1) xs.size
      | none => xs
    unless args.size == actual.getForallArity do throwError "arity {n}"
    let mut expr := actual
    for arg in args do
      let .forallE _ domain tail _ := expr | throwError "unexpected binder {n}"
      let offered ← inferType arg
      let expected ← mkForallFVars xs (← mkEq offered domain)
      checkClosed (← mkLambdaFVars xs (← mkEqRefl offered)) expected
      expr := tail.instantiate1 arg
    let oldVal := mkAppN o xs
    let newVal := mkAppN p args
    if removed.isSome then
      let expected ← mkForallFVars xs (← mkEq oldVal newVal)
      checkClosed (← mkLambdaFVars xs (← mkEqRefl oldVal)) expected
      logInfo m!"{n}: 5 to 4 arguments; equality of the two actual vectors at arbitrary E, ι, normed group instance, x and y"
    else
      let l ← inferType oldVal
      let r ← inferType newVal
      for (src,tgt) in [(l,r),(r,l)] do
        let expected ← mkForallFVars xs (← mkArrow src tgt)
        let value ← withLocalDeclD `hyp src fun h => mkLambdaFVars (xs.push h) h
        checkClosed value expected
      logInfo m!"{n}: all {xs.size} argument domains and both identity transports kernel-checked"

run_cmd liftTermElabM do
  inspectPair `testVector (some 2)
  inspectPair `project_test_none none
  inspectPair `project_test_some none
  inspectPair `feedback_test_quadratic none
