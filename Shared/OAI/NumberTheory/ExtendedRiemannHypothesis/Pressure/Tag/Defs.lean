module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Defs

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X : Type} [CommRing R]

inductive Tag (T : Bose R L X) (p : ℕ) : ℕ → Signal R L X → PL → Prop
  | bottom {x f} : Tag T p 0 x f
  | read {n x f} (hx : T.Read x f) : Tag T p n x f
  | dvd {n x f} (hx : (p : Signal R L X) ∣ x) : Tag T p n x f
  | frob {x z} {f g : PL} (hz : T.Read z g) (h : (p : Signal R L X) ∣ x ^ p - z)
      (hfg : ∀ P, p * f P ≤ g (p • P)) :
      Tag T p 1 x f
  | add {n x y f g} (hx : Tag T p n x f) (hy : Tag T p n y g) :
      Tag T p n (x + y) (f ⊓ g)
  | sup {n x f g} (hf : Tag T p n x f) (hg : Tag T p n x g) :
      Tag T p n x (f ⊔ g)
  | mono {n x f g} (hx : Tag T p n x f) (h : g ≤ f) : Tag T p n x g
  | smul {n x f} (hx : Tag T p n x f) (r : R) : Tag T p n (r • x) f
  | mul {n x y c} (hx : Tag T p n x (.const c)) (hy : T.Taps y 0) :
      Tag T p n (x * y) (.const c)
  | mul_add {a b x y c} {u : Pair}
      (hx : Tag T p a x (.const c)) (hy : Tag T p b y (.const c))
      (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c)
      (hx0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
      (hu : T.Taps x u) (huc : c ≤ u.b) :
      Tag T p (a + b) (x * y) (.const c)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
