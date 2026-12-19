module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

def evalMomentum (x : Plane) : Plane → EReal :=
  fun u => ↑⟪u, x⟫

def Momentum : Type := ↥(closure (range evalMomentum))

namespace Momentum

instance : TopologicalSpace Momentum := inferInstanceAs (TopologicalSpace ↥(closure _))

def of (x : Plane) : Momentum :=
  ⟨evalMomentum x, subset_closure (mem_range_self x)⟩

instance : Zero Momentum := ⟨of 0⟩

def coord (P : Momentum) : Plane → EReal := P.1

abbrev s (P : Momentum) : EReal := P.coord (EuclideanSpace.single 0 1)

abbrev r (P : Momentum) : EReal := P.coord (EuclideanSpace.single 1 1)

def SumsTo (X Y Z : Momentum) : Prop :=
  (X,Y,Z) ∈ closure (range (fun xy : Plane × Plane => (of xy.1, of xy.2, of (xy.1 + xy.2))))

end Momentum

structure SpectralAlgebra (k : Type) [Field k] (m : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra k carrier]
  spec : ℕ → carrier → Set Momentum
  isClosed_spec (i : ℕ) (x : carrier) : IsClosed (spec i x)
  spec_bot (x : carrier) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : carrier} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : carrier} : spec i x ⊆ spec m x
  spec_last_eq_empty {x : carrier} : spec m x = ∅ ↔ x = 0
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : carrier) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_smul_subset (i : ℕ) (c : k) (x : carrier) : spec i (c • x) ⊆ spec i x
  product {i : ℕ} {x y : carrier} {P : Momentum} (h : P ∈ spec i (x * y)) :
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ spec (a + 1) x ∧ Y ∈ spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)
  split (u : Plane) (b : ℝ) : ∃ L R : carrier →ₗ[k] carrier,
    (∀ x, L x + R x = x) ∧
    (∀ i x, spec i (L x) ⊆ spec i x ∩ {P | P.coord u ≤ b}) ∧
    (∀ i x, spec i (R x) ⊆ spec i x ∩ {P | (b : EReal) ≤ P.coord u})

namespace SpectralAlgebra

attribute [instance] ring algebra

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)

instance : CoeSort (SpectralAlgebra k m) Type := ⟨carrier⟩

def Pass (i : ℕ) (x : A) (P : Momentum) : Prop := P ∉ A.spec i x

def tau (x : A) (P : Momentum) : ℕ :=
  open scoped Classical in Nat.findGreatest (A.Pass · x P) m

end SpectralAlgebra

end OAI.NumberTheory.ExtendedRiemannHypothesis
