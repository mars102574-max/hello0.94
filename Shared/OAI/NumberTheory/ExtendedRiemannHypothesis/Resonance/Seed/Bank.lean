module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Sig
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Endpoint
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CoreTest
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

structure SeedBank (K : Type) [Field K] [NumberField K] (n : ℕ) (E : Type) where
  M : ℝ
  X : Type
  W : Type
  [fintypeX : Fintype X]
  [fintypeW : Fintype W]
  key : W → X
  Ix : X → ClockSector
  Iy : W → ClockSector
  Iw : W → ClockSector
  Ux : X → Cell
  Uy : W → Cell
  x : X → Sig n E (𝓞 K)
  y : W → Sig n E (𝓞 K)
  w : W → Sig n E (𝓞 K)
  perm : W → E → Equiv.Perm (Fin n)

namespace SeedBank

attribute [instance] fintypeX fintypeW

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} (S : SeedBank K n E)

structure ValidAt (q m C : ℕ) (Z : ℝ) (V : View Plane E) (o : Sig n E (𝓞 K)) :
    Prop where
  M_lower : 1000 * (q : ℝ) ≤ S.M
  M_upper : S.M ≤ (m : ℝ) ^ C
  card_X : Fintype.card S.X ≤ m ^ C
  card_W : Fintype.card S.W ≤ m ^ C
  sectors (i : S.W) : ClockTriple q S.M (S.Ix (S.key i)) (S.Iy i) (S.Iw i)
  ix_bound (i : S.X) : (S.Ix i).MBound S.M
  overlap (P : Plane) : Nat.card {i : S.X // (S.Ix i).interior P} ≤ 2
  width_x (i : S.X) (j : Fin n) (e : E) : WidthLE (S.x i j e) (Real.log m ^ C)
  width_y (i : S.W) (j : Fin n) (e : E) : WidthLE (S.y i j e) (Real.log m ^ C)
  holds_x (i : S.X) (j : Fin n) : V.center.HoldsOn (S.Ux i) (S.x i j)
  holds_y (i : S.W) (j : Fin n) : V.center.HoldsOn (S.Uy i) (S.y i j)
  x_wall (i : S.X) (P : Plane) :
    ¬ (S.Ix i).interior P → Z * ‖P‖ ≤ (S.Ux i).support P
  y_wall (i : S.W) (P : Plane) :
    ¬ (S.Iy i).interior P → S.M ^ 10 * ‖P‖ ≤ (S.Uy i).support P
  perm_pos (i : S.W) : V.center.Holds ((1000 : ℝ) • axis) (S.perm i)
  perm_neg (i : S.W) : V.center.Holds ((-1000 : ℝ) • axis) (S.perm i)
  eq : o = ∑ i, scramble (S.perm i) (S.w i)
  agree {k : Type} [Field k] {A : SpectralAlgebra k m} (t : CoreTest K A E) (ht : t.Available V)
      (i : S.W) (j : Fin n) (P : Momentum) (hp : (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (S.w i j - S.x (S.key i) j * S.y i j)) P
  localize {k : Type} [Field k] {A : SpectralAlgebra k m} (t : CoreTest K A E) (ht : t.Available V)
      (i : S.W) (j : Fin n) (P : Momentum) (hh : P.ClockHoriz)
      (hp : ¬ (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (S.w i j)) P

abbrev rawZ (_m : ℕ) (M : ℝ) := M ^ 10

abbrev splitZ (m : ℕ) (M : ℝ) := ((m : ℝ) * M) ^ 60

abbrev Raw (q m C : ℕ) :=
  S.ValidAt q m C (rawZ m S.M)

abbrev Valid (q m C : ℕ) :=
  S.ValidAt q m C (splitZ m S.M)

def pull {E' : Type} (f : E' → E) : SeedBank K n E' :=
  { S with
    x i j := S.x i j ∘ f
    y i j := S.y i j ∘ f
    w i j := S.w i j ∘ f
    perm i := S.perm i ∘ f }

end SeedBank

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
