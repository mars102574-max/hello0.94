module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

structure Params where
  q : ℕ
  m : ℕ
  M : ℝ
  B : ℕ
  q_lower : 1000000 ≤ q
  B_lower : q ≤ B
  m_lower : B ^ 500 ≤ m
  M_lower : 1000 * (q : ℝ) ≤ M
  m_upper : (m : ℝ) ≤ Real.exp B
  M_upper : M ≤ Real.exp B

namespace Params

variable (p : Params)

def k : ℕ := 4 * p.m * p.B

def d : ℕ := 2 * p.m * p.B

def a : ℝ := 1 / (10 * (p.q : ℝ) * p.k)

def b : ℝ := 10 / ((p.q : ℝ) * p.k)

def V : ℝ := ((p.m : ℝ) * p.M) ^ 40

def Z : ℝ := ((p.m : ℝ) * p.M) ^ 60

def r : ℕ := p.B ^ 400

def tol : ℝ := Real.exp (-((p.B : ℝ) ^ 40))

theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩

theorem bounds :
    (1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M) ∧
    ((p.m : ℝ) ≤ Real.exp p.B ∧ p.M ≤ Real.exp p.B) :=
  ⟨p.lower, p.m_upper, p.M_upper⟩

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
