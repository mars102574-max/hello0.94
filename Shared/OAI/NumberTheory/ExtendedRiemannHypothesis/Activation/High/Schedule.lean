module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Batch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Parameters

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

def radius (P : ScaleParams) : Radius where
  outer := min (1 / 4) (P.c / 4)
  outer_pos := lt_min (by norm_num) (by have := P.c_pos; positivity)
  outer_small := min_le_left ..

def Density (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ (B : Band) (c : ℝ), c < B.logLength / d →
    ∀ᶠ x in 𝓝[>] (0 : ℝ), c ≤ B.weight x w

structure Surplus (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ)
    (hist : Hist) (block : Block) (boost : Band) (gain lo hi : ℝ) : Prop where
  gain_ge : 2 ≤ gain
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  bounds : ∀ b ∈ block, b.scale ∈ Set.Icc lo hi
  disjoint : Disjoint s.core.carrier boost.carrier
  backing : ∀ b ∈ block, ∀ t ∈ boost.carrier, backed (radius P) hist b.stage t
  cutoff : ∀ b ∈ block, ∀ x ∈ b.window (radius P), ∀ p,
    p ∈ s.core.primes x ∨ p ∈ boost.primes x → s.m < p.val
  enough : ∀ b ∈ block, ∀ x ∈ b.window (radius P),
    h + gain ≤ s.m * s.core.weight x wa + boost.weight x wb

def Step (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ) (cost : Hist → ℝ) : Prop :=
  ∀ hist, ∃ U : ℝ, (hist = [] → U ≤ budget s) ∧
    ∀ {block boost gain lo hi}, Surplus s wa wb h hist block boost gain lo hi →
      cost (block :: hist) ≤ cost hist + hi * U +
        8 * exp (-gain / 2) * block.length * (hi / lo)

def Schedules (s : Scale q P) (d : ℕ) (C : ℝ) : Prop :=
  ∀ {wa wb : Nat.Primes → ℝ}, Density d wa → Density d wb →
    BandExcess s.b s.m q s.H s.core d wa →
    ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
      ∀ {ell : ℝ}, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
        ∃ hist, Covers (radius P) hist ell ∧ cost hist ≤ cost [] + 3

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
