import Direct300.Kernel.Limits
import Lean.Elab.Command
import Direct300.Pages

/-! Elaboration proposes integer endpoints. Each pair and its orientation is
checked from the defining functions by kernel reduction. -/
namespace Direct300.Kernel

structure Row where
  pair : ℕ × ℕ
  root : Psi094.EM.HasRoot pair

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

def emitPack (name : Name) (a b : Nat) (ps : List Bracket) : CommandElabM Unit := do
  let id := mkIdent name
  let lo := natLit a
  let hi := natLit b
  let vs ← ps.toArray.mapM rowTerm
  elabCommand (← `(def $id : Direct300.Kernel.Pack $lo $hi :=
    Direct300.Kernel.collect $lo $hi [$vs,*] (by decide +kernel)))
  let tree := pageId name
  elabCommand (← `(def $tree := Direct300.Pages.leaf (Direct300.Kernel.Pack.rows $id)))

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

/-- Compile a standalone interval at a specified sampling density.
The declaration contains the rows and a proof of every sign change. -/
elab "direct300_window " id:ident a:num b:num rate:num fine:num : command => do
  let x := a.getNat
  let y := b.getNat
  let d := rate.getNat
  unless x < y && d > 0 && unit % d == 0 do throwError "invalid window or density"
  let ps := scan x y d (fine.getNat != 0)
  emitPack id.getId x y ps

end Direct300.Kernel
