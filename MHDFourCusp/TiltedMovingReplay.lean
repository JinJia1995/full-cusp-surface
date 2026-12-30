import Lean
import Mathlib.Lean.Name

/-!
# Rechecking a proof with explicitly named replacements

The lower estimates use only two elementary consequences of the
density. To reuse the argument with a different density, substitute
the corresponding proved lemmas in the old proof term. The target
of each use is written out as an ordinary theorem and the entire
result is checked against it by Lean.
-/
namespace MHDFourCusp.Replay
open Lean Elab Term

private def substitute (entries : List (Name × Name)) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls =>
      (entries.find? fun p => p.1 == n).map fun k => Expr.const k.2 ls
    | _ => none

elab "rechecked_proof " src:ident " replacing "
    "[" olds:ident,+ "]" " with " "[" news:ident,+ "]" : term => do
  let original ← resolveGlobalConstNoOverload src
  let .thmInfo decl ← getConstInfo original | throwErrorAt src "Expected a theorem"
  unless olds.getElems.size == news.getElems.size do
    throwError "Numbers of source and target names must agree"
  let mut changes : List (Name × Name) := []
  for p in olds.getElems, q in news.getElems do
    let n ← resolveGlobalConstNoOverload p
    let k ← resolveGlobalConstNoOverload q
    changes := (n,k) :: changes
  let val := substitute changes (← Meta.unfoldAuxLemmas decl.value)
  Meta.check val
  pure val

end MHDFourCusp.Replay
