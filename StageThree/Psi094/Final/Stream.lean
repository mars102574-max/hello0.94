import Psi094.Final.Checks
import Direct300.Pages

/-! Fold the signed samples and the width charge along the page tree.
The equations below relate the result to the original flat-list checker. -/
namespace Psi094.Final.Eval
open Buthe Buthe.Opt.OneShotZeroBracket
set_option autoImplicit false
set_option maxHeartbeats 1400000

structure Source where
  charge : ℕ
  permitted : ℚ → Bool
  atTime : ℚ → ℚ → Ball

def Source.flat (H : ℕ) (xs : List ZeroBox) : Source :=
  ⟨total H xs, fun t => allowed H t xs, fun p t => sample H p t xs⟩

def Source.join (x y : Source) : Source :=
  ⟨x.charge + y.charge, fun t => x.permitted t && y.permitted t,
    fun p t => (x.atTime p t).add (y.atTime p t)⟩

theorem Source.append (H : ℕ) (xs ys : List ZeroBox) :
    flat H (xs ++ ys) = (flat H xs).join (flat H ys) := by
  simp only [flat, join, total_append, allowed, List.all_append, sample_append]

def foldPages (H : ℕ) {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) : Source :=
  match tree with
  | .leaf xs => .flat H (xs.map (wideBoxOfRat EM.unit20))
  | .join l r => (foldPages H l).join (foldPages H r)

theorem foldPages_eq (H : ℕ) {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) :
    foldPages H tree = Source.flat H (rs.map (wideBoxOfRat EM.unit20)) := by
  induction tree with
  | leaf => rfl
  | join _ _ ih₁ ih₂ =>
    rw [foldPages, List.map_append, Source.append, ih₁, ih₂]

def source (H : ℕ) (pre : List ZeroBox) {rs : Psi094.Shard.Data}
    (tree : Direct300.Pages rs) : Source :=
  (Source.flat H pre).join (foldPages H tree)

theorem source_eq (H : ℕ) (pre : List ZeroBox) {rs : Psi094.Shard.Data}
    (tree : Direct300.Pages rs) : source H pre tree = Source.flat H (table pre rs) := by
  rw [source,foldPages_eq,table,Source.append]

def Source.room (z : Source) (w : Band) : ℚ :=
  47/50 - Omit.Offset.price w.s w.t w.H (coefficient w.H) 0 0 -
    ((z.charge:ℚ) / tickScale + 2*w.n*((30/(w.H:ℚ)+7/1000000000)/w.H))

def Source.radius (z : Source) (p a c : ℚ) : ℚ :=
  (List.range 32).foldl (fun r j =>
    let b := z.atTime p (siteQ a step j)
    max r (|b.center - c| + b.radius)) 0

def Source.propose (z : Source) (H : ℕ) (a : ℚ) : Piece :=
  let c := (z.atTime piQ a).center
  let d := (z.atTime (-piQ) a).center
  let cost := (exponential ((a+step)/2)).2 * (piQ/H)
  ⟨1, ⟨cost,c,z.radius piQ a c,d,z.radius (-piQ) a d⟩⟩

def Source.node (z : Source) (q : Block) (t : ℚ) : Bool :=
  z.permitted t &&
  (z.atTime piQ t).fits q.plus q.plusRadius &&
  (z.atTime (-piQ) t).fits q.minus q.minusRadius

def Source.cell (z : Source) (w : Band) (q : Lattice) (i : ℕ) : Bool :=
  let a := q.origin + i * step
  let v := z.propose w.H a
  decide (v.box.accepts (z.room w)) &&
  burnOK w.H (a+v.count*step) v.box.cost &&
  (List.range (v.count+31)).all (fun j => z.node v.box (siteQ a step j))

theorem cell_eq (w : Band) (q : Lattice) (xs : List ZeroBox) (i : ℕ) :
    (Source.flat w.H xs).cell w q i = cell q w.H xs (w.room xs) i := by
  rfl

end Psi094.Final.Eval
