import Direct300.Kernel.Limits
import Lean.Elab.Command
import Direct300.Pages

namespace Direct300.Kernel

structure Row where
  pair : ℕ × ℕ
  root : Fine.HasRoot pair

def checkedRow (p : Bracket) (ok : p.check = true) : Row :=
  ⟨p.row, Bracket.sound ok⟩

def sorted (a b : ℕ) (rs : List Row) : Bool :=
  a ≤ b && Psi094.Shard.inside (a*unit) (b*unit) (rs.map Row.pair)

def collect (a b : ℕ) (rs : List Row) (ok : sorted a b rs = true) : Pack a b := by
  simp only [sorted,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨rs.map Row.pair,_,_,ok.1,ok.2,?_,rfl,rfl⟩
  intro t ht
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
  exact p.root

def adjacent (ps : Psi094.Shard.Data) : Bool :=
  ps.all (fun p => p.2 == p.1+1)

def reuse (a b : ℕ) (p : Pack a b) (_h : adjacent p.rows = true) : Pack a b := p

open Lean Elab Command

def natLit (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

def hitTerm (v : Hit) : CommandElabM (TSyntax `term) := do
  let n := natLit v.x
  let b ← if v.neg then `(true) else `(false)
  let m ← if v.euler then `(true) else `(false)
  `(Direct300.Kernel.Hit.mk $n $b $m)

def rowTerm (p : Bracket) : CommandElabM (TSyntax `term) := do
  let l ← hitTerm p.left
  let r ← hitTerm p.right
  `(Direct300.Kernel.checkedRow (Direct300.Kernel.Bracket.mk $l $r)
      (by decide +kernel))

private def pageId (name : Name) : Ident :=
  mkIdent (Name.mkSimple (name.toString ++ "_pages"))

private def emitLeaf (name : Name) : CommandElabM Unit := do
  let id := mkIdent name
  let tree := pageId name
  elabCommand (← `(def $tree := Direct300.Pages.leaf (Direct300.Kernel.Pack.rows $id)))

def packTerm (a b : Nat) (ps : List Bracket) : CommandElabM (TSyntax `term) := do
  let lo := natLit a
  let hi := natLit b
  let vs ← ps.toArray.mapM rowTerm
  `(Direct300.Kernel.collect $lo $hi [$vs,*] (by decide +kernel))

def emitPack (name : Name) (a b : Nat) (ps : List Bracket) : CommandElabM Unit := do
  let id := mkIdent name
  let term ← packTerm a b ps
  elabCommand (← `(def $id := $term))
  emitLeaf name

def emitReplacement (name : Name) (a b : Nat) (src : Ident) : CommandElabM Unit := do
  let id := mkIdent name
  let lo := natLit a
  let hi := natLit b
  elabCommand (← `(def $id : Direct300.Kernel.Pack $lo $hi :=
    Direct300.Kernel.reuse $lo $hi $src (by decide +kernel)))
  emitLeaf name

def emitJoin (name l r : Name) : CommandElabM Unit := do
  let id := mkIdent name
  let lId := mkIdent l
  let rId := mkIdent r
  elabCommand (← `(def $id := Direct300.Kernel.Pack.join $lId $rId))
  let tree := pageId name
  let ls := pageId l
  let rs := pageId r
  elabCommand (← `(def $tree : Direct300.Pages (Direct300.Kernel.Pack.rows $id) :=
    Direct300.Pages.join $ls $rs))

elab "direct300_window " id:ident a:num b:num : command => do
  let x := a.getNat
  let y := b.getNat
  unless x < y do throwError "invalid window"
  let some ps := scan x y | throwError "undecided Q80 sign or bracket"
  emitPack id.getId x y ps

elab "direct300_rescan " id:ident a:num b:num extra:num : command => do
  let x := a.getNat
  let y := b.getNat
  let bits := extra.getNat
  unless x < y && bits ≤ 60 do throwError "invalid interval or extra bits outside 0..60"
  let some ps := rescan x y bits | throwError "undecided Q80 sign or bracket in replacement"
  unless Psi094.Shard.inside (x*unit) (y*unit) (data ps) do
    throwError "replacement brackets overlap or exceed their bounds"
  emitPack id.getId x y ps

end Direct300.Kernel
