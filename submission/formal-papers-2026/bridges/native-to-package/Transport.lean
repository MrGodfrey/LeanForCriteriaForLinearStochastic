import Lean.Environment
import Lean.Util.Path
import Lean.Data.Json
import Lean.PrivateName

open Lean

private def paperPrefix := `Papers.arxiv_2610_14975

private def originalName (aliases : NameMap Name) (n : Name) : Name := Id.run do
  if paperPrefix.isPrefixOf n then
    let base := n.replacePrefix paperPrefix .anonymous
    return (aliases.find? base).getD base
  let privatePrefix := privateHeader ++ paperPrefix
  if privatePrefix.isPrefixOf n then
    if let some (.num p k) := privatePrefix? n then
      let user := (privateToUserName n).replacePrefix paperPrefix .anonymous
      return .num (p.replacePrefix privatePrefix privateHeader) k ++ user
  return n

private partial def relocate (aliases : NameMap Name) (origin : Environment) (aux : NameMap ConstantInfo) (e : Expr) : StateM (ExprStructMap Expr) Expr := do
  if let some v := (← get).get? ⟨e⟩ then return v
  let recCall := relocate aliases origin aux
  let new ← match e with
    | .const n us =>
      let mapped := originalName aliases n
      -- Generated proofs can change their private names as a result of the module system.
      -- Inline their actual compiled proof terms; every transported term is then kernel checked.
      if let some c := aux.find? n then
        if !origin.contains mapped || n.toString.contains "_proof_" || n.toString.contains "_simp_" then
          if let some val := c.value? (allowOpaque := true) then
            recCall (val.instantiateLevelParams c.levelParams us)
          else pure (.const mapped us)
        else pure (.const mapped us)
      else pure (.const mapped us)
    | .proj n i b => pure (.proj (originalName aliases n) i (← recCall b))
    | .mdata d b => pure (.mdata d (← recCall b))
    | .app a b => pure (.app (← recCall a) (← recCall b))
    | .lam n d b i => pure (.lam n (← recCall d) (← recCall b) i)
    | .forallE n d b i => pure (.forallE n (← recCall d) (← recCall b) i)
    | .letE n d v b nd => pure (.letE n (← recCall d) (← recCall v) (← recCall b) nd)
    | _ => pure e
  modify fun s => s.insert ⟨e⟩ new
  return new

private def loadObj (p : String) : IO (Array ConstantInfo) := do
  let path : System.FilePath := p
  let parts ← readModuleDataParts #[path,OLeanLevel.server.adjustFileName path,OLeanLevel.private.adjustFileName path]
  let some (d,_) := parts.back? | throw (IO.userError s!"missing private object {p}")
  return d.constants

private partial def telescope : Expr → List BinderInfo
  | .forallE _ _ e bi => bi :: telescope e
  | .mdata _ e => telescope e
  | _ => []

private partial def topParams : Expr → Array (Name × Bool × BinderInfo)
  | .forallE n d b bi => #[(n.eraseMacroScopes,d.getAppFn.constName? == some (Name.str .anonymous "Finite"),bi)] ++ topParams b
  | .mdata _ b => topParams b
  | _ => #[]

private partial def abstractions (n : Nat) (target value : Expr) : Expr := match n, target with
  | k+1, .forallE name d b mode => .lam name d (abstractions k b value) mode
  | k, .mdata _ b => abstractions k b value
  | _, _ => value

private def transport (env : Environment) (src dest : Expr) : Bool := Id.run do
  let a := topParams src
  let b := topParams dest
  if a.size != b.size then return false
  let mut order := #[]
  for i in [:a.size] do
    let fin := a[i]!.2.1
    let bIndices := (Array.range b.size).filter fun j => b[j]!.2.1 == fin
    let which := ((Array.range i).filter fun j => a[j]!.2.1 == fin).size
    let some j := bIndices[which]? | return false
    order := order.push (mkBVar (b.size - 1 - j))
  let proof := .lam (Name.str .anonymous "h") src (abstractions b.size dest (mkAppN (mkBVar b.size) order)) BinderInfo.default
  let expected := .forallE (Name.str .anonymous "h") src dest BinderInfo.default
  let result := do
    let actual ← Kernel.check env {} proof
    Kernel.isDefEq env {} actual expected
  return result.toOption == some true

def main (args : List String) : IO UInt32 := do
  let pairs :: modules := args | throw <| IO.userError "Expected pair file and original module names"
  let source := (← IO.FS.readFile pairs).splitOn "\n"
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map fun n => {module := n.toName}) {} (trustLevel := 0) (level := .private)
  let env := env.setExporting false
  let mut aliases : NameMap Name := {}
  let mut implementation : NameMap ConstantInfo := {}
  let mut loaded : Std.HashSet String := {}
  for row in source do
    if row.isEmpty then continue
    let [_, file, current, packaged] := row.splitOn "\t" | throw <| IO.userError "Invalid input row"
    aliases := aliases.insert (packaged.toName.replacePrefix paperPrefix .anonymous) current.toName
    unless loaded.contains file do
      for c in ← loadObj file do implementation := implementation.insert c.name c
      loaded := loaded.insert file
  for row in source do
    if row.isEmpty then continue
    let [_, _, curr, pkg] := row.splitOn "\t" | throw <| IO.userError "Invalid input row"
    let some a := env.find? curr.toName | throw <| IO.userError s!"Missing current declaration {curr}"
    let some b := implementation.find? pkg.toName | throw <| IO.userError s!"Missing package declaration {pkg}"
    let translated := ((relocate aliases env implementation b.type).run' {}).instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
    let typed := (Kernel.check env {} translated |>.bind fun t => do
      let expected ← Kernel.check env {} a.type
      Kernel.isDefEq env {} t expected).toOption == some true
    let ab := transport env a.type translated
    let ba := transport env translated a.type
    let equal := (Kernel.isDefEq env {} a.type translated).toOption == some true
    let describe := fun (x : Name × Bool × BinderInfo) => Json.arr #[toJson x.1.toString,toJson x.2.1,toJson (reprStr x.2.2)]
    IO.println <| (Json.mkObj [("original",toJson curr),("package",toJson pkg),
      ("package_type_well_typed_after_namespace_translation",toJson typed),("types_definitionally_equal",toJson equal),
      ("same_binder_modes",toJson (telescope a.type == telescope translated)),
      ("original_to_package",toJson ab),("package_to_original",toJson ba),
      ("original_binders",toJson ((topParams a.type).map describe)),
      ("package_binders",toJson ((topParams translated).map describe))]).compress
    unless typed && ab && ba do return 1
  return 0
