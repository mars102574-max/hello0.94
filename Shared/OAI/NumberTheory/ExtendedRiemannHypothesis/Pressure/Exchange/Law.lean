module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Defs

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

def TagCover {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
    (D : LocalData R K p) (T : Bose R L X) (z : Signal R L X)
    (f g : PL) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (l : α → PL) (δ : α → ℝ),
      (∀ a, n a ≤ p ∧ T.Tag p (n a) z (l a) ∧ 0 < δ a) ∧
      (∀ P, max 0 (g P) < f P → ∃ a,
        f P ≤ max 0 (g P) + n a * D.beta ∧ f P + δ a ≤ l a P)

class EnvelopeLaw : Prop where
  compare {R K L X ι : Type} [CommRing R] [Field K] [CharZero K]
    [Finite L] [Finite X] [Finite ι] {p : ℕ} [Fact p.Prime]
    (D : LocalData R K p) (T : Bose R L X)
    (plus minus : ι → Mask) (z : ι → Signal R L X)
    (hz : ∀ i, T.Taps (z i) 0) (h0 : ∀ i, (plus i).profile 0 < 0)
    (hc : ∀ i, D.TagCover T (z i) (plus i).profile (minus i).profile) :
    D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.normPress H t minus z)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
