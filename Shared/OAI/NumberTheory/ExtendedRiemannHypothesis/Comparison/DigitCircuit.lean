module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.TagTest
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Saturation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Certificates

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

variable {K : Type} [Field K] [NumberField K]
variable {sa : ScaleParams}

structure FullDigit (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {ι : Type} [Fintype ι] (lows : ι → Low Q E) {n : ℕ} (o z : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ C)
  height (i : Fin n) (e : E) :
    WidthLE (z i e) (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * Real.log d.R ^ C)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (z i)) (Momentum.of P)
  birth :
    H.center V + charge lows ≤ J.center (V.withLows lows) + n * (C / d.R)
  peel (i : Fin n) :
    (V.withLows lows).Knows Q.q (fun e => Q.red s.N (z i e - Q.β d.j * o i e)) F
  standalone : Saturation Q J C d F (V.withLows lows) o

def HasDigitCircuits (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ (d : Digit s) (F : Profile), ApertureProfile F →
      ∀ᶠ n in Filter.atTop,
        ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
          (ι : Type) (_ : Fintype ι)
          (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
          FullDigit Q H J C d F V lows o z

lemma FullDigit.mono {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    {C C' : ℕ} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
    {E : Type} [Finite E] {V : View Plane E}
    {ι : Type} [Fintype ι] {lows : ι → Low Q E} {n : ℕ} {o z : Fin n → E → 𝓞 K}
    (h : FullDigit Q H J C d F V lows o z) (hC : C ≤ C') :
    FullDigit Q H J C' d F V lows o z where
  low := h.low.mono le_rfl (pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC)
  height i e σ := (h.height i e σ).trans (by
    have := d.one_le_log_R
    split <;> gcongr)
  tag := h.tag
  birth := h.birth.trans (by have := d.R_pos; gcongr)
  peel := h.peel
  standalone := h.standalone.mono hC

end OAI.NumberTheory.ExtendedRiemannHypothesis
