import Psi094.Final.Checks
import Direct300.Pages

namespace Psi094.Final.Eval
open Buthe Buthe.Opt.OneShotZeroBracket
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure Reading where
  ok : Bool
  plus : Ball
  minus : Ball

def Reading.add (x y : Reading) : Reading :=
  ⟨x.ok && y.ok, x.plus.add y.plus, x.minus.add y.minus⟩

def reading (H : ℕ) (t : ℚ) (b : ZeroBox) : Reading :=
  let g := mid H b
  let u := trig (g*t)
  let ok := match u with
    | none => false
    | some (c,s) => fits128 c && fits128 s
  let cs := u.getD (Native.Fx.zero, Native.Fx.zero)
  let c : Ball := ⟨centerQ cs.1,epsilon⟩
  let s : Ball := ⟨centerQ cs.2,epsilon⟩
  let im := s.mul (-imQ H g)
  let weighted (p : ℚ) :=
    (((c.mul (reQ H p g)).add im).mul (2*b.multiplicity)).rounded
  ⟨ok, weighted piQ, weighted (-piQ)⟩

def readings (H : ℕ) (t : ℚ) (xs : List ZeroBox) : Reading :=
  xs.foldr (fun b z => (reading H t b).add z) ⟨true,⟨0,0⟩,⟨0,0⟩⟩

theorem readings_eq (H : ℕ) (t : ℚ) (xs : List ZeroBox) :
    readings H t xs =
      ⟨allowed H t xs, sample H piQ t xs, sample H (-piQ) t xs⟩ := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (reading H t b).add (readings H t xs) = _
    rw [ih]
    simp only [Reading.add, allowed, InRange, List.all_cons, Bool.decide_eq_true]
    rfl

structure Source where
  charge : ℕ
  read : ℚ → Reading

def Source.flat (H : ℕ) (xs : List ZeroBox) : Source :=
  ⟨total H xs, fun t => readings H t xs⟩

def Source.join (x y : Source) : Source :=
  ⟨x.charge + y.charge, fun t => (x.read t).add (y.read t)⟩

theorem Source.append (H : ℕ) (xs ys : List ZeroBox) :
    flat H (xs ++ ys) = (flat H xs).join (flat H ys) := by
  simp only [flat, join, total_append, readings_eq, Reading.add, allowed, List.all_append,
    sample_append]

def foldPages (H : ℕ) {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) : Source :=
  match tree with
  | .leaf xs => .flat H (xs.map (wideBoxOfRat Direct300.Fine.den))
  | .join l r => (foldPages H l).join (foldPages H r)

theorem foldPages_eq (H : ℕ) {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) :
    foldPages H tree = Source.flat H (rs.map (wideBoxOfRat Direct300.Fine.den)) := by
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

def enclosure (f : Reading → Ball) : List Reading → Ball
  | [] => ⟨0,0⟩
  | x::xs =>
    let b := f x
    let ends := xs.foldl (fun r y =>
      let v := f y
      (min r.1 (v.center-v.radius),max r.2 (v.center+v.radius)))
      (b.center-b.radius,b.center+b.radius)
    hull ends.1 ends.2

theorem enclosure_map (f : Reading → Ball) (g : ℕ → Reading) :
    enclosure f ((List.range 32).map g) = enclose (fun j => f (g j)) := by
  rw [show List.range 32 = 0 :: (List.range 31).map Nat.succ from List.range_succ_eq_map]
  simp only [List.map_cons,enclosure,List.foldl_map]
  rfl

def Reading.fits (v : Reading) (b : Block) : Bool :=
  v.ok && v.plus.fits b.plus b.plusRadius && v.minus.fits b.minus b.minusRadius

def windowBox (H : ℕ) (a : ℚ) (xs : List Reading) : Block :=
  let c := enclosure Reading.plus xs
  let d := enclosure Reading.minus xs
  let cost := (exponential ((a+step)/2)).2 * (piQ/H)
  ⟨cost,c.center,c.radius,d.center,d.radius⟩

def checkWindow (H : ℕ) (B a : ℚ) (xs : List Reading) : Bool :=
  let b := windowBox H a xs
  (xs.length == 32) && decide (b.accepts H step B) &&
    burnOK H (a + (↑(1:ℕ):ℚ)*step) b.cost &&
    xs.all (fun v => v.fits b)

def Source.cell (z : Source) (w : Band) (q : Lattice) (i : ℕ) : Bool :=
  let a := q.origin + i * step
  checkWindow w.H (z.room w) a ((List.range 32).map fun k => z.read (siteQ a step k))

theorem cell_eq (w : Band) (q : Lattice) (xs : List ZeroBox) (i : ℕ) :
    (Source.flat w.H xs).cell w q i = cell q w.H xs (w.room xs) i := by
  unfold Source.cell checkWindow windowBox
  simp only [Source.flat, readings_eq, enclosure_map, List.all_map]
  rfl

end Psi094.Final.Eval
