module

public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)

structure CoreTest (K : Type) [Field K] [NumberField K]
    {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) (E : Type) where
  red : 𝓞 K →+* k
  φ : (E → k) →ₐ[k] A

namespace CoreTest

variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ}
variable {A : SpectralAlgebra k m} {E : Type} (t : CoreTest K A E)

def eval : (E → 𝓞 K) →+* A :=
  t.φ.toRingHom.comp (RingHom.pi fun e => t.red.comp (Pi.evalRingHom _ e))

def Available (V : View Plane E) : Prop :=
  ∀ ⦃u : Plane⦄ ⦃x : E → k⦄, V.center.Holds u x →
    ∀ ⦃P : Momentum⦄, ((3 / 4 : ℝ) : EReal) < P.coord u →
      A.Pass m (t.φ x) P

lemma eval_apply (x : E → 𝓞 K) : t.eval x = t.φ (t.red ∘ x) := rfl

lemma eval_const (c : 𝓞 K) : t.eval (fun _ => c) = algebraMap k A (t.red c) :=
  t.φ.commutes (t.red c)

lemma eval_smul (c : 𝓞 K) (x : E → 𝓞 K) :
    t.eval (c • x) = (t.red c) • t.eval x := by
  change t.eval ((fun _ => c) * x) = _
  rw [map_mul, eval_const, Algebra.smul_def]

variable {F : Type}

def project (f : E → F) : CoreTest K A F where
  red := t.red
  φ := t.φ.comp (AlgHom.pi (fun e => Pi.evalAlgHom k _ (f e)))

@[simp]
lemma project_eval (f : E → F) (x : F → 𝓞 K) :
    (t.project f).eval x = t.eval (x ∘ f) := rfl

variable {t : CoreTest K A E} {V : View Plane E}

lemma Available.pass (h : t.Available V) {u : Plane} {x : E → 𝓞 K}
    (hx : V.center.Holds u x)
    {P : Momentum} (hP : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    A.Pass m (t.eval x) P :=
  h (hx.map t.red) hP

lemma Available.project (h : t.Available V) {W : View Plane F} {f : E → F}
    (hf : W.comap f ≤ V.center) : (t.project f).Available W :=
  fun _ _ hx _ hP => h (hx.pull_center hf) hP

lemma Available.mono (h : t.Available V) {W : View Plane E} (hw : W ≤ V.center) :
    t.Available W :=
  fun _ _ hx _ hP => h (hx.pull_center (f := id) hw) hP

end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
