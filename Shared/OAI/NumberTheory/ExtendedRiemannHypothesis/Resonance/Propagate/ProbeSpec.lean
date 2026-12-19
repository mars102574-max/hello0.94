module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.SeedDepth
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor Probes

def Setup.Seeded {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    (s : Setup p V n (ZMod q)) (d : Depth q E) : Prop :=
  ∀ {i h x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k →
    ∀ j, d.Has (d.ι (x j)) (p.seedDep i)

structure ProbePropagation : Prop where
  base {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → ∀ {X : ℝ → ℝ}, (∀ t u, X t - X u ≤ p.B ^ 4 * |t - u|) →
    (∀ j, d.Has (d.ι (s.Y j)) (fun P => p.c * X (P 0))) →
    ∀ j, d.Has (d.ι (s.b j)) (fun P => p.c * p.k * X (P 0 / p.k))
  seed {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → (∀ j, d.Has (d.ι (s.Y j)) p.seedBase) → s.Seeded d

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
