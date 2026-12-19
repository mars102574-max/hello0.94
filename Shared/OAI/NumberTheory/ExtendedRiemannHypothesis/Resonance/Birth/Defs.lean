module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

structure State where
  E : Type
  [finite : Finite E]
  [nonempty : Nonempty E]
  view : View Plane E

attribute [instance] State.finite State.nonempty

noncomputable abbrev State.center (S : State) := S.view.center

structure Hom (S T : State) where
  proj : T.E → S.E
  map : S.center.comap proj ≤ T.center

variable {S T U V : State}

instance : CoeFun (Hom S T) (fun _ => T.E → S.E) := ⟨Hom.proj⟩

def Hom.id (S : State) : Hom S S :=
  ⟨fun x => x, fun _ _ _ h => h⟩

def Hom.trans (f : Hom S T) (g : Hom T U) : Hom S U :=
  ⟨f ∘ g, fun _ _ _ h => f.map (g.map h)⟩

structure Square (f : Hom S T) (g : Hom S U) (h : Hom T V) (i : Hom U V) : Prop where
  comm (x : V.E) : f (h x) = g (i x)
  pair (x : T.E) (y : U.E) (hxy : f x = g y) : ∃ z : V.E, h z = x ∧ i z = y
  rel {s : Plane} {x y : V.E} :
    T.center.rel s (h x) (h y) → U.center.rel s (i x) (i y) → V.center.rel s x y

def Nominal (f : Hom S T) (b ε : ℝ) : Prop :=
  ∀ ⦃U V : State⦄ ⦃g : Hom S U⦄ ⦃h : Hom T V⦄ ⦃i : Hom U V⦄, Square f g h i →
    ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)

structure Born (f : Hom S T) (ε : ℝ) : Prop where
  surj : Function.Surjective f
  nominal : ∃ b : ℝ, Nominal f b ε

def Can (S : State) (ε : ℝ) {A : Type} (P : (T : State) → Hom S T → (T.E → A) → Prop) :
    Prop :=
  ∃ (T : State) (f : Hom S T), Born f ε ∧ ∃ x : T.E → A,
    ∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
