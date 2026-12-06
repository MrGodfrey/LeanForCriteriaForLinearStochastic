import Lean.Environment

open Lean

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "expected the candidate public .olean"
  let (data,_) ← readModuleData path
  for suffix in [`obstruction,`flag,`stack,`natural,`nulls,`usual,`timeMeasure,`spacetime,
      `Step.eval,`IsIto,`vectorIntegral] do
    let n := `Papers.arxiv_2610_14975.LinearStochastic.Palomar ++ suffix
    let some info := data.constants.find? (·.name == n) | throw <| IO.userError s!"absent public constant: {n}"
    unless info.value?.isSome do throw <| IO.userError s!"no body in public object: {n}"
    IO.println s!"{n}: body present in exported object"
  return 0
