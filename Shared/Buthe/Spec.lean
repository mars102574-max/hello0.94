module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace Buthe

def PsiBoundOn (lo hi : ℕ) : Prop :=
  ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
    |Chebyshev.psi x - x| ≤ (47 / 50 : ℝ) * Real.sqrt x

def IsZeroInBand (lo hi : ℕ) (z : ℂ) : Prop :=
  0 < z.re ∧ z.re < 1 ∧ (lo : ℝ) < z.im ∧ z.im ≤ (hi : ℝ) ∧ riemannZeta z = 0

def CriticalLineOn (lo hi : ℕ) : Prop :=
  ∀ z : ℂ, IsZeroInBand lo hi z → z.re = (1 / 2 : ℝ)

structure ZeroBox where
  lower : ℚ
  upper : ℚ
  multiplicity : ℕ

def ZeroBox.contains (b : ZeroBox) (z : ℂ) : Prop :=
  (b.lower : ℝ) ≤ z.im ∧ z.im ≤ (b.upper : ℝ)

def ValidZeroList (lo hi : ℕ) (boxes : List ZeroBox) : Prop :=
  CriticalLineOn lo hi ∧
  boxes.Pairwise (fun a b => a.upper < b.lower) ∧
  (∀ b ∈ boxes, b.lower ≤ b.upper ∧ b.upper - b.lower ≤ (1 / 2 ^ 64 : ℚ) ∧
    0 < b.multiplicity ∧
    (∃! z : ℂ, IsZeroInBand lo hi z ∧ b.contains z) ∧
    (∀ z : ℂ, IsZeroInBand lo hi z → b.contains z →
      analyticOrderAt riemannZeta z = b.multiplicity)) ∧
  (∀ z : ℂ, IsZeroInBand lo hi z → ∃ b ∈ boxes, b.contains z)

def IsolateZerosOn (lo hi : ℕ) : Prop :=
  ∃ boxes : List ZeroBox, ValidZeroList lo hi boxes

structure SliceZeroEvidence (sumHeight tailHeight : ℕ) where
  boxes : List ZeroBox
  valid : ValidZeroList 0 sumHeight boxes
  orderedHeights : sumHeight ≤ tailHeight
  tailOnLine : CriticalLineOn sumHeight tailHeight

end Buthe
