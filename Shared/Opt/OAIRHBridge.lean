import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import Buthe.Spec
import Buthe.AnalyticCertificate

namespace Buthe.Opt.OAIRHBridge

open Buthe

theorem riemannHypothesis_OAI : _root_.RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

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

def sliceEvidence_anyTail {sumHeight tailHeight : ℕ} (h : sumHeight ≤ tailHeight)
    (boxes : List Buthe.ZeroBox) (hval : Buthe.ValidZeroList 0 sumHeight boxes) :
    Buthe.SliceZeroEvidence sumHeight tailHeight where
  boxes := boxes
  valid := hval
  orderedHeights := h
  tailOnLine := criticalLineOn_of_OAI_RH sumHeight tailHeight

def sliceEvidence_extendTail {sumHeight oldTail newTail : ℕ}
    (e : Buthe.SliceZeroEvidence sumHeight oldTail) (h : sumHeight ≤ newTail) :
    Buthe.SliceZeroEvidence sumHeight newTail where
  boxes := e.boxes
  valid := e.valid
  orderedHeights := h
  tailOnLine := criticalLineOn_of_OAI_RH sumHeight newTail

theorem finiteZeroTerm_extendTail (p : Buthe.AnalyticParameters)
    (e : Buthe.SliceZeroEvidence p.sumHeight p.tailHeight)
    (newTail : ℕ) (h : p.sumHeight ≤ newTail) (x : ℝ) :
    Buthe.finiteZeroTerm { p with tailHeight := newTail } (sliceEvidence_extendTail e h) x =
      Buthe.finiteZeroTerm p e x :=
  rfl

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

theorem psiBoundOn_of_analyticCertificate_withOAI_RH {lo hi : ℕ}
    (cert : Buthe.AnalyticCertificate lo hi none)
    (newTail : ℕ) (h : cert.params.sumHeight ≤ newTail) :
    Buthe.PsiBoundOn lo hi :=
  (analyticCertificate_withOAI_RH cert newTail h).bound

end Buthe.Opt.OAIRHBridge
