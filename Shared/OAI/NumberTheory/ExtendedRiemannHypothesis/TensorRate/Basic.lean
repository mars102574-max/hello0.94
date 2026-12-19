module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S X : Type} [Field K]

def Reads {J : Type} (L : Layout S X) (t : J → X → K) (s : S) : Prop :=
  ∀ j k x y, t j x ≠ 0 → t k y ≠ 0 → L.rel s x y → j = k

abbrev stamp {J I : Type} [Finite X] [Fintype J] [Finite I]
    (L : Layout S X) (t : J → X → K) (b : I → S) : Raw K S :=
  Raw.of (L.prod (Layout.shared b J)) (∑ j,
    tmul (t j) (fun y => if y = fun _ => j then 1 else 0))

structure IsPoint (f : Obj K S → ℝ) : Prop where
  nonneg (x) : 0 ≤ f x
  zero : f 0 = 0
  one : f 1 = 1
  res {x y} : x.Res y → f y ≤ f x
  mul (x y) : f (x*y) = f x * f y
  direct {J X : Type} [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) :
    f (Raw.of L (∑ j, t j)).obj = ∑ j, f (Raw.of L (t j)).obj

def Point (K S : Type) [Field K] := {f : Obj K S → ℝ // IsPoint f}

instance : TopologicalSpace (Point K S) := by unfold Point; infer_instance
instance : CoeFun (Point K S) (fun _ => Obj K S → ℝ) := ⟨Subtype.val⟩

def Scaled (p : Obj K S → ℝ) : Prop :=
  (∀ x, p x = 0) ∨
  ∃ φ : Point K S, ∃ a : ℝ, 0 < a ∧ ∀ x, p x = a * Real.logb 2 (φ x)

def IsRates (p : Obj K S → ℝ) : Prop :=
  ∀ s : Finset S, Scaled (fun x => p (Obj.map (Subtype.val : s → S) x))

def Rates (K S : Type) [Field K] := {p : Obj K S → ℝ // IsRates p}

instance : TopologicalSpace (Rates K S) := by unfold Rates; infer_instance
instance : CoeFun (Rates K S) (fun _ => Obj K S → ℝ) := ⟨Subtype.val⟩

def Rates.d (p : Rates K S) (a b : S) : ℝ :=
  p (Raw.edge K a b (Fin 2)).obj

def Rates.width (p : Rates K S) {I : Type} [Finite I] (g : I → S) : ℝ :=
  p (Raw.label K g (Fin 2)).obj

def ConeRates [SMul ℝ S] (p : Obj K S → ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x, p (Obj.map (r • ·) x) = r * p x

def SoftEq {J : Type} [Fintype J] (w y : ℝ) (x : J → ℝ) : Prop :=
  if 0 < w then y ^ w⁻¹ = ∑ j, x j ^ w⁻¹
  else ∀ b : ℝ, y ≤ b ↔ 0 ≤ b ∧ ∀ j, x j ≤ b

structure FloorPrice (p : Price K Plane) : Prop where
  d : p.d = dist
  cone : ConeRates (p : Obj K Plane → ℝ)
  least (q : Price K Plane) (hq : q.d = dist) (h : ∀ x, q x ≤ p x) : q = p

def cash (p : Obj K S → ℝ) (x : Obj K S) : ℝ := if x = 0 then 0 else Real.exp (p x)

structure Exact (p : Obj K Plane → ℝ) : Prop where
  zero : p 0 = 0
  res {x y} : x.Res y → y ≠ 0 → p y ≤ p x
  cone : ConeRates p
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  direct {J X : Type} [Fintype J] [Finite X]
    (s : Finset Plane) (hs : s.Nonempty)
    (L : Layout Plane X) (hL : L.supp ⊆ s) (t : J → X → K)
    (h : ∀ a ∈ s, Reads L t a) :
    SoftEq (Flat.width s) (cash p (Raw.of L (∑ j, t j)).obj)
      (fun j => cash p (Raw.of L (t j)).obj)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
