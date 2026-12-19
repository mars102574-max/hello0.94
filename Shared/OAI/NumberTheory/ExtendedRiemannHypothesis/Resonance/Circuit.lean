module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Sig
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}

def Held (V : View Plane E) (U : Cell) (x : Sig n E R) : Prop :=
  ∀ l, V.center.HoldsOn U (x l)

structure Setup (p : Params q) (V : View Plane E) (n : ℕ) (R : Type) where
  walls : Walls p
  ctrl : E → Equiv.Perm (Fin n)
  Y : Sig n E R
  hctrl : V.center.HoldsOn p.S ctrl
  hY : Held V p.Kin Y

def Setup.b (s : Setup p V n R) : Sig n E R :=
  scramble s.ctrl s.Y

structure Branch (p : Params q) (n : ℕ) (E R : Type) where
  x : p.Bin → Sig n E R
  y : p.Bin → Sig n E R
  w : p.Bin → p.Bin → p.Bin → Sig n E R

structure Fork (p : Params q) (n : ℕ) (E R : Type) where
  fst : Branch p n E R
  snd : Branch p n E R

variable [CommRing R]

open scoped Classical in
def retained (d : ℕ) (i j : p.Bin) : Finset p.Bin :=
  {l | i.Retain j l d}

@[simp]
theorem mem_retained {d : ℕ} {i j l : p.Bin} :
    l ∈ retained d i j ↔ i.Retain j l d := by
  classical
  simp [retained]

def Branch.out (g : Branch p n E R) (d : ℕ) : Sig n E R :=
  ∑ i, ∑ j, ∑ l ∈ retained d i j, g.w i j l

def Fork.raw (f : Fork p n E R) (ctrl : E → Equiv.Perm (Fin n)) (d : ℕ) :
    Sig n E R :=
  scramble ctrl (f.fst.out d) - f.snd.out d

structure Branch.Valid (g : Branch p n E R) (V : View Plane E) (W : Walls p)
    (U : Cell) (X Y : Sig n E R) : Prop where
  sum_x : ∑ i, g.x i = X
  sum_y : ∑ j, g.y j = Y
  sum_w (i j) : ∑ l, g.w i j l = g.x i * g.y j
  held_x (i) : Held V (U ⊔ W.poly i) (g.x i)
  held_y (j) : Held V (p.Kup ⊔ W.poly j) (g.y j)
  held_w (i j l) : Held V (p.Kcom ⊔ W.poly l) (g.w i j l)

structure Fork.Valid (f : Fork p n E R) (s : Setup p V n R)
    (a v : Sig n E R) : Prop where
  fst : f.fst.Valid V s.walls p.Kin s.Y (scramble s.ctrl⁻¹ v)
  snd : f.snd.Valid V s.walls p.Kdown a v

structure Gap (p : Params q) (V : View Plane E) (x u a : Sig n E R) : Prop where
  add_eq : u + a = x
  held_up : Held V p.Kup u
  held_down : Held V p.Kdown a

inductive Run (s : Setup p V n R) (u a : Sig n E R) : ℕ → Sig n E R → Prop
| start (split : Gap p V s.b u a) : Run s u a 1 u
| step {d : ℕ} {v v' a' : Sig n E R} {f : Fork p n E R}
    (prev : Run s u a d v) (valid : f.Valid s a v)
    (split : Gap p V (f.raw s.ctrl (d + 1)) v' a') :
    Run s u a (d + 1) v'

def Fork.Final (f : Fork p n E R) (s : Setup p V n R) : Prop :=
  ∃ u a v, Run s u a (p.k - 1) v ∧ f.Valid s a v

def Pulse (s : Setup p V n R) (o : Sig n E R) : Prop :=
  ∃ f : Fork p n E R, f.Final s ∧ f.raw s.ctrl p.k = o

inductive Derived (s : Setup p V n R) : ℕ → ℕ → Sig n E R → Prop
| input : Derived s 1 0 s.Y
| mono {d h h' x} (dx : Derived s d h x) (le : h ≤ h') : Derived s d h' x
| zero {d h} (hd : 0 < d) : Derived s d h 0
| sub {d h x y} (dx : Derived s d h x) (dy : Derived s d h y) :
    Derived s d h (x - y)
| perm {d h x π} (dx : Derived s d h x) (hπ : V.center.HoldsOn p.S π) :
    Derived s d (h + 1) (scramble π x)
| gap {d h x u a} (dx : Derived s d h x) (split : Gap p V x u a) :
    Derived s d h u
| fan {d h} {z : p.Bin → Sig n E R} (dz : Derived s d h (∑ i, z i))
    (held : ∀ i, Held V (p.Kcom ⊔ s.walls.poly i) (z i))
    (i : p.Bin) :
    Derived s d h (z i)
| filtered {d h x y} {z : p.Bin → Sig n E R} {i j l : p.Bin}
    (dx : Derived s 1 h x) (dy : Derived s d h y)
    (hx : Held V (p.Kcom ⊔ s.walls.poly i) x)
    (hy : Held V (p.Kcom ⊔ s.walls.poly j) y)
    (sum : ∑ l, z l = x * y)
    (held : ∀ l, Held V (p.Kcom ⊔ s.walls.poly l) (z l))
    (retain : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (z l)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
