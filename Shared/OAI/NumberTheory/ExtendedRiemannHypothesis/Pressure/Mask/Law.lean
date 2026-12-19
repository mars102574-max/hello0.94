module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Law

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

class Mask.Law : Prop extends toBoseLaw : Bose.Law where
  lower {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) (z : Signal R L X) :
    T.press P t w + (M.dummy t : EReal) ≤
      (T.mask M z).press P t (BoseWeight.rename Sum.inl w)
  upper {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (hg : M.profile 0 < g 0) :
    (T.mask M z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t w + (M.dummy t : EReal) +
        (↑(∫ x, (M.profile x - g x)⁺ ∂bose t) : EReal)
  tap {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (a : Pair) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (ha : a.b < g 0) :
    (T.addTap a z).press P t w ≤
      T.press P t w + (↑(∫ x, (a x - g x)⁺ ∂bose t) : EReal)

end OAI.NumberTheory.ExtendedRiemannHypothesis
