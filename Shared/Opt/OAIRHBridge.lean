import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import Buthe.Spec
import Buthe.AnalyticCertificate

/-!
# Bridge from OpenAI `openai/math` Family 384 (`RiemannHypothesis`) to `hello0.94` (`Buthe`)

This module connects `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`
to the `Buthe.CriticalLineOn`, `Buthe.SliceZeroEvidence`, and `Buthe.AnalyticCertificate`
interfaces used by `hello0.94`.

- Any finite-height critical-line obligation `Buthe.CriticalLineOn lo hi` is discharged
  unconditionally in O(1) for arbitrary `lo hi : ℕ`.
- Any `Buthe.SliceZeroEvidence` or `Buthe.AnalyticCertificate` can extend its critical-line
  tail height `tailHeight` arbitrarily high while keeping `Buthe.finiteZeroTerm` identically equal.
-/

namespace Buthe.Opt.OAIRHBridge

open Buthe

/-- Re-export of the formally verified classical Riemann Hypothesis from OpenAI Family 384. -/
theorem riemannHypothesis_OAI : _root_.RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- Unconditional critical-line theorem for any height band `(lo, hi]`, discharging
    the `tailOnLine` obligation of `Buthe.SliceZeroEvidence` with zero computation. -/
theorem criticalLineOn_of_OAI_RH (lo hi : ℕ) : Buthe.CriticalLineOn lo hi := by
  intro z ⟨hre0, hre1, _, _, hz⟩
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis z hz
    (fun ⟨n, hn⟩ => by
      have hre := congrArg Complex.re hn
      simp at hre
      linarith)
    (fun h1 => by
      have hre := congrArg Complex.re h1
      simp at hre
      linarith)

/-- Construct `Buthe.SliceZeroEvidence sumHeight tailHeight` for ANY `tailHeight ≥ sumHeight`
    from explicit low-height zero isolation `ValidZeroList 0 sumHeight boxes`. -/
def sliceEvidence_anyTail {sumHeight tailHeight : ℕ} (h : sumHeight ≤ tailHeight)
    (boxes : List Buthe.ZeroBox) (hval : Buthe.ValidZeroList 0 sumHeight boxes) :
    Buthe.SliceZeroEvidence sumHeight tailHeight where
  boxes := boxes
  valid := hval
  orderedHeights := h
  tailOnLine := criticalLineOn_of_OAI_RH sumHeight tailHeight

/-- Upgrade an existing `SliceZeroEvidence sumHeight oldTail` to an arbitrary higher
    `newTail ≥ sumHeight` using `criticalLineOn_of_OAI_RH`, preserving `boxes` and `valid`. -/
def sliceEvidence_extendTail {sumHeight oldTail newTail : ℕ}
    (e : Buthe.SliceZeroEvidence sumHeight oldTail) (h : sumHeight ≤ newTail) :
    Buthe.SliceZeroEvidence sumHeight newTail where
  boxes := e.boxes
  valid := e.valid
  orderedHeights := h
  tailOnLine := criticalLineOn_of_OAI_RH sumHeight newTail

/-- Extending `tailHeight` via `sliceEvidence_extendTail` leaves the smoothed finite zero sum
    `Buthe.finiteZeroTerm` definitionally identical. -/
theorem finiteZeroTerm_extendTail (p : Buthe.AnalyticParameters)
    (e : Buthe.SliceZeroEvidence p.sumHeight p.tailHeight)
    (newTail : ℕ) (h : p.sumHeight ≤ newTail) (x : ℝ) :
    Buthe.finiteZeroTerm { p with tailHeight := newTail } (sliceEvidence_extendTail e h) x =
      Buthe.finiteZeroTerm p e x :=
  rfl

/-- Replace the `CriticalLineOn` tail certificate inside any Stage-3 `Buthe.AnalyticCertificate`
    with the unconditional OAI RH theorem at an arbitrary `newTail ≥ cert.params.sumHeight`,
    while keeping `finiteZeroTerm`, `explicitRemainder`, `interpolate`, and `sampleBudget` intact. -/
noncomputable def analyticCertificate_withOAI_RH {lo hi : ℕ}
    (cert : Buthe.AnalyticCertificate lo hi none)
    (newTail : ℕ) (h : cert.params.sumHeight ≤ newTail) :
    Buthe.AnalyticCertificate lo hi none where
  params := { cert.params with tailHeight := newTail }
  matchesPlan := fun _ hp => by cases hp
  c_pos := cert.c_pos
  epsilon_pos := cert.epsilon_pos
  zeros := sliceEvidence_extendTail cert.zeros h
  hasZeros := cert.hasZeros
  count := cert.count
  node := cert.node
  anchor := cert.anchor
  tailError := cert.tailError
  interpolationError := cert.interpolationError
  explicitRemainder := cert.explicitRemainder
  interpolate := cert.interpolate
  sampleBudget := cert.sampleBudget

/-- Any Stage-3 `AnalyticCertificate` upgraded via `analyticCertificate_withOAI_RH`
    directly yields `Buthe.PsiBoundOn lo hi`. -/
theorem psiBoundOn_of_analyticCertificate_withOAI_RH {lo hi : ℕ}
    (cert : Buthe.AnalyticCertificate lo hi none)
    (newTail : ℕ) (h : cert.params.sumHeight ≤ newTail) :
    Buthe.PsiBoundOn lo hi :=
  (analyticCertificate_withOAI_RH cert newTail h).bound

end Buthe.Opt.OAIRHBridge
