module

public import Architect.Content

public meta section

open Lean Meta Elab

namespace Architect

structure Config where
  statement : Option String := none
  hasProof : Option Bool := none
  proof : Option String := none
  uses : Array Name := #[]
  excludes : Array Name := #[]
  usesLabels : Array String := #[]
  excludesLabels : Array String := #[]
  proofUses : Array Name := #[]
  proofExcludes : Array Name := #[]
  proofUsesLabels : Array String := #[]
  proofExcludesLabels : Array String := #[]
  notReady : Bool := false
  discussion : Option Nat := none
  title : Option String := none
  latexEnv : Option String := none
  latexLabel : Option String := none
  trace : Bool := false
deriving Repr

syntax blueprintSingleUses := "-"? (ident <|> str)
syntax blueprintUses := "[" blueprintSingleUses,* "]"

def elabBlueprintUses : TSyntax ``blueprintUses →
    CoreM (Array Name × Array Name × Array String × Array String)
  | `(blueprintUses| [$[$usesStx:blueprintSingleUses],*]) => do
    let uses ← usesStx.filterMapM fun
      | `(blueprintSingleUses| $id:ident) => some <$> tryResolveConst id
      | _ => pure none
    let excludes ← usesStx.filterMapM fun
      | `(blueprintSingleUses| -$id:ident) => some <$> tryResolveConst id
      | _ => pure none
    let usesLabels := usesStx.filterMap fun
      | `(blueprintSingleUses| $str:str) => some str.getString
      | _ => none
    let excludesLabels := usesStx.filterMap fun
      | `(blueprintSingleUses| -$str:str) => some str.getString
      | _ => none
    return (uses, excludes, usesLabels, excludesLabels)
  | _ => throwUnsupportedSyntax

syntax blueprintStatementOption := &"statement" " := " plainDocComment
syntax blueprintHasProofOption := &"hasProof" " := " (&"true" <|> &"false")
syntax blueprintProofOption := &"proof" " := " plainDocComment
syntax blueprintUsesOption := &"uses" " := " blueprintUses
syntax blueprintProofUsesOption := &"proofUses" " := " blueprintUses
syntax blueprintTitleOption := &"title" " := " (plainDocComment <|> str)
syntax blueprintNotReadyOption := &"notReady" " := " (&"true" <|> &"false")
syntax blueprintDiscussionOption := &"discussion" " := " num
syntax blueprintLatexEnvOption := &"latexEnv" " := " str
syntax blueprintLatexLabelOption := &"latexLabel" " := " str

syntax blueprintOption := "("
  blueprintStatementOption <|>
  blueprintHasProofOption <|> blueprintProofOption <|>
  blueprintUsesOption <|> blueprintProofUsesOption <|>
  blueprintTitleOption <|>
  blueprintNotReadyOption <|> blueprintDiscussionOption <|>
  blueprintLatexEnvOption <|> blueprintLatexLabelOption ")"
syntax blueprintOptions := (ppSpace str)? (ppSpace blueprintOption)*

/--
The `blueprint` attribute tags a constant to add to the blueprint.

You may optionally add:
- `"latex-label"`: The LaTeX label to use for the node (default: the Lean name).
- `statement := /-- ... -/`: The statement of the node in LaTeX.
- `hasProof := true`: If the node has a proof part (default: true if the node is a theorem).
- `proof := /-- ... -/`: The proof of the node in LaTeX (default: the docstrings in proof tactics).
- `uses := [a, "b"]`: The dependencies of the node, as Lean constants or LaTeX labels (default: inferred from the used constants).
- `proofUses := [a, "b"]`: The dependencies of the proof of the node, as Lean constants or LaTeX labels (default: inferred from the used constants).
- `title := /-- Title -/`: The title of the node in LaTeX.
- `notReady := true`: Whether the node is not ready.
- `discussion := 123`: The discussion issue number of the node.
- `latexEnv := "lemma"`: The LaTeX environment to use for the node (default: "theorem" or "definition").

For more information, see [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect).

Use `blueprint?` to show the raw data of the added node.
-/
syntax (name := blueprint) "blueprint" "?"? blueprintOptions : attr

@[inherit_doc blueprint]
macro "blueprint?" opts:blueprintOptions : attr => `(attr| blueprint ? $opts)

def elabBlueprintConfig : Syntax → CoreM Config
  | `(attr| blueprint%$_tk $[?%$trace?]? $[$label?:str]? $[$opts:blueprintOption]*) => do
    let mut config : Config := { trace := trace?.isSome }
    if let some latexLabel := label? then config := { config with latexLabel := latexLabel.getString }
    for stx in opts do
      match stx with
      | `(blueprintOption| (statement := $doc)) =>
        let statement := (← getDocStringText doc).trimAscii.copy
        config := { config with statement }
      | `(blueprintOption| (hasProof := true)) =>
        config := { config with hasProof := some true }
      | `(blueprintOption| (hasProof := false)) =>
        config := { config with hasProof := some false }
      | `(blueprintOption| (proof := $doc)) =>
        let proof := (← getDocStringText doc).trimAscii.copy
        config := { config with proof }
      | `(blueprintOption| (uses := $uses)) =>
        let (uses, excludes, usesLabels, excludesLabels) ← elabBlueprintUses uses
        config := { config with
          uses := config.uses ++ uses, excludes := config.excludes ++ excludes,
          usesLabels := config.usesLabels ++ usesLabels, excludesLabels := config.excludesLabels ++ excludesLabels }
      | `(blueprintOption| (proofUses := $uses)) =>
        let (uses, excludes, usesLabels, excludesLabels) ← elabBlueprintUses uses
        config := { config with
          proofUses := config.proofUses ++ uses, proofExcludes := config.proofExcludes ++ excludes,
          proofUsesLabels := config.proofUsesLabels ++ usesLabels, proofExcludesLabels := config.proofExcludesLabels ++ excludesLabels }
      | `(blueprintOption| (title := $str:str)) =>
        config := { config with title := str.getString }
      | `(blueprintOption| (title := $doc:docComment)) =>
        config := { config with title := (← getDocStringText doc).trimAscii.copy }
      | `(blueprintOption| (notReady := true)) =>
        config := { config with notReady := true }
      | `(blueprintOption| (notReady := false)) =>
        config := { config with notReady := false }
      | `(blueprintOption| (discussion := $n)) =>
        config := { config with discussion := n.getNat }
      | `(blueprintOption| (latexEnv := $str)) =>
        config := { config with latexEnv := str.getString }
      | `(blueprintOption| (latexLabel := $str)) =>
        config := { config with latexLabel := str.getString }
      | _ => throwUnsupportedSyntax
    return config
  | _ => throwUnsupportedSyntax

def hasProof (name : Name) (cfg : Config) : CoreM Bool := do
  return cfg.hasProof.getD (cfg.proof.isSome || wasOriginallyTheorem (← getEnv) name)

def mkStatementPart (_name : Name) (cfg : Config) (hasProof : Bool) : CoreM NodePart := do
  return {
    text := cfg.statement.getD "",
    uses := cfg.uses, excludes := cfg.excludes,
    usesLabels := cfg.usesLabels, excludesLabels := cfg.excludesLabels,
    latexEnv := cfg.latexEnv.getD (if hasProof then "theorem" else "definition")
  }

def mkProofPart (_name : Name) (cfg : Config) : CoreM NodePart := do
  return {
    text := cfg.proof.getD "",
    uses := cfg.proofUses, excludes := cfg.proofExcludes,
    usesLabels := cfg.proofUsesLabels, excludesLabels := cfg.proofExcludesLabels,
    latexEnv := "proof"
  }

def mkNode (name : Name) (cfg : Config) : CoreM Node := do
  trace[blueprint.debug] "mkNode {.ofConstName name} {repr cfg}"
  let latexLabel := cfg.latexLabel.getD name.toString
  if ← hasProof name cfg then
    let statement ← mkStatementPart name cfg true
    let proof ← mkProofPart name cfg
    return { cfg with name, latexLabel, statement, proof }
  else
    let statement ← mkStatementPart name cfg false
    return { cfg with name, latexLabel, statement, proof := none }

initialize registerBuiltinAttribute {
    name := `blueprint
    descr := "Adds a node to the blueprint"
    applicationTime := .afterCompilation
    add := fun name stx kind => do
      unless kind == AttributeKind.global do throwError "invalid attribute 'blueprint', must be global"
      let cfg ← elabBlueprintConfig stx
      withOptions (fun o => if cfg.trace then o.set `trace.blueprint true else o) do

      let node ← mkNode name cfg
      blueprintExt.add name node
      modifyEnv fun env => addLeanNameOfLatexLabel env node.latexLabel name
      trace[blueprint] "Blueprint node added:\n{repr node}"

  }

end Architect
