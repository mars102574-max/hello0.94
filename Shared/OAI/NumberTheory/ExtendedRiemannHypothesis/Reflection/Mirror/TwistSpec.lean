module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K : Type} [Field K]

structure CoreLaws (p : Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ) : Prop where
  zero : t 0 = 0
  one : t 1 = 0
  res {x y} : Obj.Res x y → t y ≤ t x
  mul_le (x y) : t (x * y) ≤ t x + t y
  mul_page1 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page1 S) y) = t x + p y
  mul_page2 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page2 S) y) = t x + p y

structure Laws (p : Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ)
    : Prop extends CoreLaws p t where
  wire (D : Type) [Finite D] [Nonempty D] :
    t (Raw.edge K (page1 S tip) (page2 S tip) D).obj = 2 * bits D

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate Filter Topology

variable {A : Type}

def double (a : A → Plane) (b : Plane) (S : Finset Plane) : Option A → Pages S :=
  (Option.elim · (page2 S b) (page1 S ∘ a))

abbrev mirrorRaw (K : Type) [Field K] [Finite A]
    (a : A → Plane) (b : Plane) (S : Finset Plane) (D : Type) [Finite D] (n : ℕ) :
    Raw K Plane :=
  stamp (Layout.shared (Option.elim · b a) (Fin n → D))
    (fun (π : Equiv.Perm (Fin n)) x =>
      if ∀ i, x none ∘ π = x (some i) then (1 : K) else 0)
    (Subtype.val : S → Plane)

def Statement : Prop :=
  ∀ {K : Type} [Field K] [Finite K] {S : Finset Plane}, Controls S →
    ∀ (p : Price K Plane), p.d = dist →
      ∃ t : Obj K (Pages S) → ℝ, Laws p t ∧
        ∀ {A : Type} [Finite A] [Nonempty A] (a : A → Plane) (b : Plane), b ∉ S →
          ∀ (D : Type) [Finite D] [Nonempty D],
            Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
              wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
              (𝓝 (t (Raw.label K (double a b S) D).obj))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
