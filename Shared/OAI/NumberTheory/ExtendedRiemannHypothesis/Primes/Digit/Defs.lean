module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain

def WidthLE {R : Type*} [Semiring R] (x : R) (h : ℝ) : Prop :=
  ∀ σ : R →+* ℂ, ‖σ x‖ ≤ Real.exp h

def digitCost (K : Type) [Field K] [NumberField K] (q : ℕ) : ℝ :=
  Real.log q / Module.finrank ℚ K

structure DigitPrime (K : Type) [Field K] [NumberField K] where
  q : ℕ
  prime_q : Nat.Prime q
  p : HeightOneSpectrum (𝓞 K)
  β : ℕ → 𝓞 K
  β_zero : β 0 = 1
  span_β (j) : Ideal.span {β j} = p.asIdeal ^ j
  red (j : ℕ) : 𝓞 K →+* ZMod (q ^ j)
  ker_red (j) : RingHom.ker (red j) = p.asIdeal ^ j
  rep (j : ℕ) : ZMod (q ^ j) → 𝓞 K
  red_rep (j) (x) : red j (rep j x) = x
  C : ℝ
  C_pos : 0 < C
  width_rep' (j) (x) : WidthLE (rep j x) (j * digitCost K q + C)
  width_β' (j) : WidthLE (β j) (j * digitCost K q + C)
  β_lower' (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp ((j : ℝ) * digitCost K q - C) ≤ ‖σ (β j)‖

abbrev HasDigitPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ P : DigitPrime K, n < P.q

namespace DigitPrime

attribute [simp] β_zero red_rep

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

instance : Fact (Nat.Prime P.q) := ⟨P.prime_q⟩

abbrev c : ℝ := digitCost K P.q

abbrev α : 𝓞 K := P.β 1

def res : 𝓞 K →+* ZMod P.q :=
  (ZMod.ringEquivCongr (pow_one P.q)).toRingHom.comp (P.red 1)

def repOne : ZMod P.q → 𝓞 K :=
  fun x => P.rep 1 ((ZMod.ringEquivCongr (pow_one P.q)).symm x)

end DigitPrime

end OAI.NumberTheory.ExtendedRiemannHypothesis
