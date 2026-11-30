import Formal

/-! A2: dependency footprint. For a theorem, walk the constants used in the types and values of
all declarations in the `OMA` namespace that it reaches, and count the external constants by the
package they come from. -/

open Lean Elab Command

def isOurs (n : Name) : Bool := (`OMA).isPrefixOf n

partial def walk (env : Environment) : List Name → NameSet → NameSet → NameSet × NameSet
  | [], ours, ext => (ours, ext)
  | n :: rest, ours, ext =>
    if ours.contains n then walk env rest ours ext else
    match env.find? n with
    | none => walk env rest ours ext
    | some ci =>
      let used := ci.type.getUsedConstants ++
        (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
      let new := used.toList.filter isOurs
      let ext := used.toList.filter (fun m => !isOurs m) |>.foldl (fun s m => s.insert m) ext
      walk env (new ++ rest) (ours.insert n) ext

elab "#deps " id:ident : command => do
  let env ← getEnv
  let (ours, ext) := walk env [id.getId] {} {}
  let roots := ext.toList.map fun c =>
    match env.getModuleIdxFor? c with
    | some i => (env.header.moduleNames[i.toNat]!).getRoot
    | none => `unknown
  let count (r : Name) := (roots.filter (· == r)).length
  let ourUser := ours.toList.filter (fun n => !n.isInternal)
  logInfo m!"{id.getId}: local declarations reached {ourUser.length} (with auxiliary {ours.size}); external constants {ext.size}: Mathlib {count `Mathlib}, Init {count `Init}, Lean {count `Lean}, Std {count `Std}, Batteries {count `Batteries}, other {ext.size - count `Mathlib - count `Init - count `Lean - count `Std - count `Batteries}"

#deps OMA.S_mo_337612.lower_bound
#deps OMA.S_mo_337612.main
#deps OMA.Schur.chern_core
#deps OMA.Schur.ConvexArc.exists_parallel
#deps OMA.Schur.schur
#deps OMA.Schur.angle_le_length
#deps OMA.Schur.schur_of_curvature
#deps OMA.Schur.lower_bound_of_schur
#deps OMA.Schur.admissible_of_norm_deriv_deriv_le_one
