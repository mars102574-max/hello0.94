module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Band
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Rigid
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open Filter Set
open OAI.NumberTheory.Transcendence.Tensor

variable {k : Type} [Field k] {m : ℕ}

def Tagged (A : SpectralAlgebra k m) (i : ℕ) (x : A) (U : Set Plane) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U → A.Pass i x P

def Tracks (U : Set Plane) (u : Momentum → Prop) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U ↔ u P

variable {A : SpectralAlgebra k m} {i j : ℕ} {x y : A} {U V W : Set Plane} {u v : Momentum → Prop}

lemma Tracks.of_stable (hu : Momentum.Stable u)
    (h : ∀ p, p ∈ U ↔ u (Momentum.of p)) : Tracks U u :=
  fun P => (hu P).mono fun p hp => (h p).trans hp

lemma Tracks.inter (hu : Tracks U u) (hv : Tracks V v) :
    Tracks (U ∩ V) (fun P => u P ∧ v P) :=
  fun P => ((hu P).and (hv P)).mono fun _ hp => and_congr hp.1 hp.2

lemma Tracks.tagged_iff (h : Tracks U u) :
    Tagged A i x U ↔ ∀ P, u P → A.Pass i x P := by
  constructor
  · intro ht P hu
    obtain ⟨_, hp, hp'⟩ := ((h P).and (ht P)).exists
    exact hp' (hp.mpr hu)
  · intro ht P
    exact (h P).mono fun _ hp hmem => ht P (hp.mp hmem)

lemma Tagged.subset (h : Tagged A i x U) (hv : V ⊆ U) :
    Tagged A i x V :=
  fun P => (h P).mono fun _ hp hmem => hp (hv hmem)

lemma Tagged.union (h : Tagged A i x U) (h' : Tagged A i x V) :
    Tagged A i x (U ∪ V) :=
  fun P => ((h P).and (h' P)).mono fun _ hp hmem => Or.elim hmem hp.1 hp.2

lemma Tagged.mul {X Y : Set Plane} {w : Momentum → Prop}
    (hx : Tagged A i x U) (hy : Tagged A j y V)
    (hx' : Tagged A m x Xᶜ) (hy' : Tagged A m y Yᶜ)
    (hw : Tracks W w) (hne : (0 : Plane) ∉ W)
    (hgeom : ∀ p q : Plane, p + q ∈ W → p ∈ X → q ∈ Y → p ∈ U ∧ q ∈ V) :
    Tagged A (i + j) (x * y) W := by
  rw [hw.tagged_iff]
  intro P hp hfail
  obtain ⟨Px, Py, a, b, hadd, ha, hb, _, _, hab⟩ := A.product hfail
  have hwP := (hw P).mono fun _ h => h.mpr hp
  have hn : Px ≠ 0 ∨ Py ≠ 0 := by
    by_contra! h
    rw [h.1, h.2, Momentum.sumsTo_zero_right] at hadd
    rw [hadd, ← Momentum.of_zero, Momentum.rigid_of, eventually_pure] at hwP
    exact hne hwP
  obtain ⟨p, q, ⟨hX, hU⟩, ⟨hY, hV⟩, hW⟩ :=
    hadd.realize ((hx' Px).and (hx Px)) ((hy' Py).and (hy Py)) hwP
  obtain ⟨hp', hq'⟩ := hgeom p q hW
    (of_not_not fun h => hX h (A.spec_subset_last _ ha))
    (of_not_not fun h => hY h (A.spec_subset_last _ hb))
  have hi : i ≤ a := le_of_not_gt fun h => hU hp' (A.spec_mono h ha)
  have hj : j ≤ b := le_of_not_gt fun h => hV hq' (A.spec_mono h hb)
  exact (add_le_add hi hj).not_gt (hab hn)

lemma Window.tracks_band {q : ℕ} {p : Params q} (w : Window p)
    {i : ℕ} (hi : 0 < i) (h : ℕ) :
    Tracks (w.band i h) (fun P => ∃ s : ℝ, P.s = s ∧ s / i ∈ w.trims h) := by
  let L := (w.left + h * (p.B ^ 8)⁻¹) * i
  let R := (w.right - h * (p.B ^ 8)⁻¹) * i
  have hreal (s : ℝ) :
      s / i ∈ w.trims h ↔ ((L : EReal) ≤ s ∧ (s : EReal) ≤ R) := by
    simp only [EReal.coe_le_coe_iff]
    exact and_congr (le_div_iff₀ (by positivity)) (div_le_iff₀ (by positivity))
  intro P
  filter_upwards [Momentum.stableObs_s.ge L P, Momentum.stableObs_s.le R P] with z hl hr
  change ((L : EReal) ≤ (Momentum.of z).s ↔ _) at hl
  change ((Momentum.of z).s ≤ (R : EReal) ↔ _) at hr
  change z 0 / i ∈ w.trims h ↔ _
  rw [hreal, ← Momentum.of_s, hl, hr]
  constructor
  · rintro ⟨hl, hr⟩
    have e : (P.s.toReal : EReal) = P.s :=
      EReal.coe_toReal
        (lt_of_le_of_lt hr (EReal.coe_lt_top _)).ne
        (lt_of_lt_of_le (EReal.bot_lt_coe _) hl).ne'
    exact ⟨_, e.symm, (hreal _).mpr (e.symm ▸ ⟨hl, hr⟩)⟩
  · rintro ⟨s, hs, hb⟩
    rw [hs]
    exact (hreal s).mp hb

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
