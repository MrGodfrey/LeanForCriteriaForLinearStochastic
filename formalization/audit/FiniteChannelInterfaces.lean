import LinearStochastic.BrownianDelayedTarget
import LinearStochastic.BrownianInitialTrivial
import Lean

/-!
Run from the formalization directory with `lake env lean audit/FiniteChannelInterfaces.lean`.
Compare the actual types of the historical and finite-channel interfaces. Bridge terms take
an arbitrary proof as input; they do not cite either of the two theorems to be compared.
-/

open Lean Meta Elab Command MeasureTheory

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

private def verify (env : Environment) (src dst : Expr) (omitProbability : Bool := false) : TermElabM Unit := do
  let .ok term := bridge src dst omitProbability | throwError "cannot construct bridge"
  let some actual := (Kernel.check env {} term).toOption | throwError "ill-typed bridge"
  let required := Expr.forallE `input src dst .default
  unless (Kernel.isDefEq env {} actual required).toOption == some true do
    throwError "kernel found a different target type"

/-- Weaken the all-index helper's statement only to its original finite-channel domain.
The unchanged hypotheses and conclusion are checked definitionally after the binder insertion. -/
private def bindAt (e : Expr) (i : Nat) (c : Binder) : Except String Expr := do
  if i == 0 then return .forallE c.name c.domain (e.liftLooseBVars 0 1) c.mode
  let .forallE n d b bi := e | throw "bad insertion point"
  return .forallE n d (← bindAt b (i-1) c) bi

private def types (original general : Name) : TermElabM (Expr × Expr) := do
  let a ← getConstInfo original
  let b ← getConstInfo general
  unless a.levelParams.length == b.levelParams.length do throwError "different universe counts"
  return (a.type, b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param))

run_cmd liftTermElabM do
  let env ← getEnv
  for (ns, label) in [
    (`JointUsualBrownianGlobal, "coordinateForward"), (`JointUsualBrownianGlobal, "pairForward"),
    (`BrownianInitialTrivial, "natural_initial_constant"), (`BrownianInitialTrivial, "usual_initial_constant"),
    (`BrownianInitialTrivial, "vector_initial_constant"), (`BrownianDelayedTarget, "continuous_scalar"),
    (`BrownianDelayedTarget, "continuous_target"), (`BrownianDelayedTarget, "delayed_tendsto")] do
    let name := `LinearStochastic ++ ns ++ label.toName
    let (old, finite) ← types name (`LinearStochastic ++ ns ++ (label ++ "_of_finite").toName)
    let os := (telescope old).toArray
    let fs := (telescope finite).toArray
    let some i := channel? os | throwError "missing original channel in {name}"
    let some j := channel? fs | throwError "missing finite channel in {name}"
    unless os[i]!.domain.getAppFn.isConstOf `Fintype && fs[j]!.domain.getAppFn.isConstOf `Finite do
      throwError "wrong class conversion for {name}"
    verify env old finite
    verify env finite old
    logInfo m!"{name}: both complete types transported"

  let (old, general) ← types `LinearStochastic.UsualVersionFiltration.usual_eq_of_ae
    `LinearStochastic.UsualVersionFiltration.usual_eq_of_ae_complete
  let bs := (telescope old).toArray
  let some i := channel? bs | throwError "missing original finite channel"
  let some j := bs.findIdx? (·.domain.getAppFn.isConstOf `MeasureTheory.IsProbabilityMeasure)
    | throwError "missing original probability instance"
  verify env general old true
  let .ok first := bindAt general i bs[i]! | throwError "invalid index restriction"
  let .ok restored := bindAt first j bs[j]! | throwError "invalid measure restriction"
  unless (Kernel.isDefEq env {} old restored).toOption == some true do
    throwError "the general version theorem does not recover its exact original type"
  logInfo "usual_eq_of_ae: restriction recovers its exact original type"

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (μ.toProbabilityMeasure : Measure Ω) = μ := rfl

example {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    (P : Measure Ω).toProbabilityMeasure = P := rfl

private def verifyAt (expected : Expr) (term : Syntax) : TermElabM Unit := do
  let e ← Elab.Term.elabTermEnsuringType term expected
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars e
  let env ← getEnv
  unless (Kernel.check env {} expected).isOk do throwError "ill-formed target"
  let ok := (Kernel.check env {} value).bind fun t => Kernel.isDefEq env {} t expected
  unless ok.toOption == some true do throwError "closed bridge failed kernel validation"

run_cmd liftTermElabM do
  let a ← getConstInfo `LinearStochastic.UsualVersionFiltration.repaired_usual_eq
  let b ← getConstInfo `LinearStochastic.UsualVersionFiltration.repaired_usual_eq_probabilityMeasure
  let right := b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
  verifyAt (← mkArrow a.type right) (← `(
    fun h {Ω ι} [m : MeasurableSpace Ω] [Finite ι] {P : ProbabilityMeasure Ω}
        [c : (P : Measure Ω).IsComplete] {W} hm hw =>
      @h Ω ι m (Fintype.ofFinite ι) (P : Measure Ω) inferInstance c W hm hw))
  verifyAt (← mkArrow right a.type) (← `(
    fun h {Ω ι} [m : MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
        [c : μ.IsComplete] {W} hm hw =>
      @h Ω ι m (Finite.of_fintype ι) μ.toProbabilityMeasure c W hm hw))
  logInfo "repaired_usual_eq: both complete types transported"
