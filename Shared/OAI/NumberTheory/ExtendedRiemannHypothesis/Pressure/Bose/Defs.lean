module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Signal
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Weight
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

structure Bose (R L X : Type) [CommRing R] where
  label : View Plane L
  row : X → Pair
  I : Type
  [fin : Finite I]
  loc : I → Pair
  tap : I → Signal R L X

attribute [instance] Bose.fin

namespace Bose

variable {R S L L' X Y : Type} [CommRing R] [CommRing S]

inductive Taps (T : Bose R L X) : Signal R L X → Pair → Prop
  | tap (i : T.I) : Taps T (T.tap i) (T.loc i)
  | row (x : X) : Taps T (Signal.var x) (T.row x)
  | has {z : L → R} {s : Plane} (h : T.label.center.Has s z) :
      Taps T (Signal.C z) ⟨s, 0⟩
  | zero (a : Pair) : Taps T 0 a
  | add {x y : Signal R L X} {a : Pair}
      (hx : Taps T x a) (hy : Taps T y a) : Taps T (x + y) a
  | mul {x y : Signal R L X} {s : Plane} {a b : ℝ}
      (hx : Taps T x ⟨s, a⟩) (hy : Taps T y ⟨s, b⟩) : Taps T (x * y) ⟨s, a + b⟩
  | convex {z : Signal R L X} {a b : Pair}
      (ha : Taps T z a) (hb : Taps T z b) {u v : ℝ}
      (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1) :
      Taps T z (u • a + v • b)
  | lower {z : Signal R L X} {s : Plane} {a b : ℝ}
      (ha : Taps T z ⟨s, a⟩) (h : b ≤ a) : Taps T z ⟨s, b⟩

inductive Read (T : Bose R L X) : Signal R L X → PL → Prop
  | tap {z : Signal R L X} {a : Pair} (h : T.Taps z a) : Read T z a.pl
  | add {x y : Signal R L X} {f g : PL} (hx : Read T x f) (hy : Read T y g) :
      Read T (x + y) (f ⊓ g)
  | sup {z : Signal R L X} {f g : PL} (hf : Read T z f) (hg : Read T z g) :
      Read T z (f ⊔ g)
  | mono {z : Signal R L X} {f g : PL} (hf : Read T z f) (h : g ≤ f) :
      Read T z g

def Tapped (T : Bose R L X) (z : Signal R L X) (f : PL) : Prop :=
  f.Cvx ∧ ∀ a : Pair, a.pl ≤ f → T.Taps z a

structure Embeds (T : Bose R L X) (U : Bose R L Y) (f : X → Y) : Prop where
  inj : Function.Injective f
  label : T.label.center ≤ U.label.center
  row (x : X) : U.row (f x) = T.row x
  tap (i : T.I) : U.Taps (Signal.rename f (T.tap i)) (T.loc i)

def empty (R : Type) [CommRing R] (V : View Plane L) : Bose R L Empty where
  label := V
  row := Empty.elim
  I := Empty
  loc := Empty.elim
  tap := Empty.elim

def addTaps (T : Bose R L X) {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X) :
    Bose R L X where
  label := T.label
  row := T.row
  I := T.I ⊕ J
  loc := Sum.elim T.loc a
  tap := Sum.elim T.tap z

def addTap (T : Bose R L X) (a : Pair) (z : Signal R L X) : Bose R L X :=
  T.addTaps (fun _ : Unit => a) (fun _ => z)

def addRows (T : Bose R L X) (r : Y → Pair) : Bose R L (X ⊕ Y) where
  label := T.label
  row := Sum.elim T.row r
  I := T.I
  loc := T.loc
  tap i := Signal.rename Sum.inl (T.tap i)

def map (T : Bose R L X) (f : R →+* S) : Bose S L X where
  label := T.label
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.map f (T.tap i)

def comap (T : Bose R L X) (f : L' → L) : Bose R L' X where
  label := T.label.comap f
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.comap f (T.tap i)

def setLabel (T : Bose R L X) (V : View Plane L) : Bose R L X :=
  { T with label := V }

def prod (T : Bose R L X) (U : Bose R L' Y) : Bose R (L × L') (X ⊕ Y) where
  label := T.label.prod U.label
  row := Sum.elim T.row U.row
  I := T.I ⊕ U.I
  loc := Sum.elim T.loc U.loc
  tap := Sum.elim
    (fun i => Signal.comap Prod.fst (Signal.rename Sum.inl (T.tap i)))
    (fun i => Signal.comap Prod.snd (Signal.rename Sum.inr (U.tap i)))

def place (T : Bose R L X) (r : X → Pair) (a : T.I → Pair) : Bose R L X :=
  { T with row := r, loc := a }

def model {I : Type} [Finite I] [Fintype X] (r : X → Pair) (a : I → Pair)
    (A : I → X → R) : Bose R Unit X where
  label := ⊥
  row := r
  I := I
  loc := a
  tap i := Signal.lin (A i) Signal.var

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis
