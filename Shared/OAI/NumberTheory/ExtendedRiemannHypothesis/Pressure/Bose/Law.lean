module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Press
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Shift
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

structure LawAt {R K : Type} [CommRing R] [Field K] (P : Pricing R K) (t : ℝ) : Prop where
  press_empty {L : Type} [Finite L] [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V)
  press_comap {L L' X : Type} [Finite L] [Finite L'] [Finite X]
      (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w
  press_prod {L L' X Y : Type} [Finite L] [Finite L'] [Finite X] [Finite Y]
      (T : Bose R L X) (U : Bose R L' Y) (w : BoseWeight K L X) (u : BoseWeight K L' Y) :
    (T.prod U).press P t (BoseWeight.prod w u) = T.press P t w + U.press P t u
  press_addRows {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L X) (r : Y → Pair) (w : BoseWeight K L X) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w
  press_mono {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (h : T.Embeds U f)
      (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w)
  press_convex {L X : Type} [Finite L] [Finite X]
      (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
      {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
      (w : BoseWeight K L X) :
    (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).press P t w ≤
      (u : EReal) * (T.place r₁ a₁).press P t w + (v : EReal) * (T.place r₂ a₂).press P t w
  shift_le {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
      (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
      (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
      (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w
  model_translate {X I : Type} [Fintype X] [Finite I]
      (r : X → Pair) (a : I → Pair) (A : I → X → R) (s : Pair) :
    (model (fun x => r x + s) (fun i => a i + s) A).press P t =
      (model r a A).press P t
  affine_lower {L X Y I : Type} [Finite L] [Finite X] [Fintype Y] [Finite I]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
      (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.press P t w + (model r a A).press P t ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).press P t (BoseWeight.rename Sum.inl w)
  increment {L X Y I J : Type} [Finite L] [Finite X] [Fintype Y] [Finite I] [Finite J]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
      (A : I → Y → R) (B : J → Y → R)
      (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
      (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
      (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t
  wire (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ)

class Law : Prop extends Graded.Law where
  at_scale {R K : Type} [CommRing R] [Field K] (P : Pricing R K) {t : ℝ} (ht : 0 < t) :
    LawAt P t

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
