module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Depth
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Batch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type}

structure Tariff (q : ℕ) (T : View Plane E) where
  depth : Batch q E → Depth q E
  request {X : Batch q E} {x} {f : PL} : (x, f) ∈ X → (depth X).Has ((depth X).ι x) f
  holds (X) {V x} : T.center.Holds V x →
    (depth X).Has ((depth X).ι x) (fun P ↦ ⟪V, P⟫)
  persist {X Y x g} (h : X ⊆ Y) :
    (depth X).Has ((depth X).ι x) g → (depth Y).Has ((depth Y).ι x) g
  cost : Batch q E → ℝ
  empty : cost ∅ = 0
  mono {X Y} : Good Y → X ⊆ Y → cost X ≤ cost Y
  inc {X x f} {g : Plane → ℝ} : Good X → IsProbe f →
    Measurable g → (∀ P, 0 ≤ g P) →
    (depth X).Has ((depth X).ι x) g →
    cost (insert (x, f) X) ≤ cost X + ∫ P, max (f P - g P) 0 ∂radial
  convex {X f} (hX : Good X) (hf : IsProbe f) {i : Type} [Finite i] (x : E → i → ZMod q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ cost (X ∪ singleBand x (t • f)))

namespace Tariff

variable {q : ℕ} {T : View Plane E} (D : Tariff q T)

theorem nonneg {X} (hX : Good X) : 0 ≤ D.cost X :=
  D.empty ▸ D.mono hX (Set.empty_subset X)

theorem inc_band {X f} {g : Plane → ℝ}
    (hX : Good X) (hf : IsProbe f)
    {i : Type} [Finite i] (x : E → i → ZMod q)
    (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ a, (D.depth X).Has ((D.depth X).ι (fun e ↦ x e a)) g) :
    D.cost (X ∪ singleBand x f) ≤
      D.cost X + Nat.card i * ∫ P, max (f P - g P) 0 ∂radial := by
  classical
  cases nonempty_fintype i
  let z : i → (E → ZMod q) × PL := fun a ↦ ((fun e ↦ x e a), f)
  let c := ∫ P, max (f P - g P) 0 ∂radial
  change D.cost (X ∪ Set.range z) ≤ D.cost X + Nat.card i * c
  suffices ∀ s : Finset i,
      D.cost (X ∪ z '' (s : Set i)) ≤ D.cost X + s.card * c by
    simpa [Nat.card_eq_fintype_card] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    have hgood : Good (X ∪ z '' (s : Set i)) :=
      hX.union ((Good.singleBand x hf).subset (Set.image_subset_range _ _))
    exact (D.inc hgood hf hg hg0 (D.persist Set.subset_union_left (hd a))).trans
      (add_le_add_left ih _)

theorem request_band {X f} {i : Type} (x : E → i → ZMod q)
    (h : singleBand x f ⊆ X) (a : i) :
    (D.depth X).Has ((D.depth X).ι (fun e ↦ x e a)) f :=
  D.request (h (singleBand_mem _ _ _))

end Tariff
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
