module

public import Lean
public meta import Batteries.Lean.NameMapAttribute
public import Architect.Basic

public meta section

open Lean Elab Tactic Meta

namespace Architect

namespace ProofDocString

abbrev State := SMap Name (Array String)
abbrev Entry := Name × String

private def addEntryFn (s : State) (e : Entry) : State :=
  match s.find? e.1 with
  | none => s.insert e.1 #[e.2]
  | some es => s.insert e.1 (es.push e.2)

initialize proofDocStringExt : SimplePersistentEnvExtension Entry State ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addEntryFn
    addImportedFn := fun es => mkStateFromImportedEntries addEntryFn {} es |>.switch
    asyncMode := .async .asyncEnv
  }

end ProofDocString

open ProofDocString

def addProofDocString (env : Environment) (name : Name) (doc : String) : Environment :=
  proofDocStringExt.addEntry (asyncDecl := name) env (name, doc)

def getProofDocString (env : Environment) (name : Name) : String :=
  "\n\n".intercalate <|
    proofDocStringExt.getState (asyncDecl := name) env |>.find? name |>.getD #[] |>.toList

elab (name := tacticDocComment) docComment:plainDocComment t:tactic : tactic => do
  let some name ← Term.getDeclName? | throwError "could not get declaration name"
  if isPrivateName name then
    throwError "cannot have proof docstrings in private names (this is a bug, not a feature)"
  let doc := (← getDocStringText ⟨docComment⟩).trimAscii.copy
  modifyEnv fun env => addProofDocString env name doc
  evalTactic t

elab "blueprint_using" " [" ids:ident,* "]" : tactic => do
  for id in ids.getElems do
    let used ← realizeGlobalConstNoOverloadWithInfo id
    let info ← getConstInfo used
    let lvls := List.replicate info.numLevelParams Level.zero
    let ty := info.instantiateTypeLevelParams lvls
    let const := mkConst used lvls
    liftMetaTactic1 fun g => do
      let g' ← g.define (← mkFreshBinderNameForTactic `blueprint_using) ty const
      let (_, g'') ← g'.intro1P
      return g''

/--
`sorry_using [a, b]` is the same as `sorry`, but adds `a` and `b` as dependencies for the blueprint metadata.

It is basically similar to `let := a; let := b; sorry`.
-/
elab (name := tacticSorryUsing) "sorry_using" " [" ids:ident,* "]" : tactic => do
  evalTactic (← `(tactic| blueprint_using [$[$ids],*]))
  liftMetaTactic1 fun g => do
    let mut g := g
    for h in ← getLocalHyps do
      g ← g.define (← mkFreshBinderNameForTactic `sorry_using) (← inferType h) h
      (_, g) ← g.intro1P
    g.admit (synthetic := false)
    return g

@[inherit_doc tacticSorryUsing]
macro (name := termSorryUsing) "sorry_using" " [" ids:ident,* "]" : term =>
  `(term| by sorry_using [$[$ids],*])

end Architect
