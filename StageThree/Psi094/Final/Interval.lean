import Psi094.Final.Tables
import Psi094.Final.Mesh

namespace Psi094.Final
open Buthe Buthe.Opt.Stage3ExplicitFormula
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The real interval is (l,u]. H is a zero height, n is its cumulative count,
and s,t bracket the square root throughout the real interval. -/
structure Band where
  l : ℕ
  u : ℕ
  H : ℕ
  n : ℕ
  s : ℕ
  t : ℕ

abbrev Band.Admissible (w : Band) : Prop :=
  4294967296 ≤ w.l ∧ w.l < w.u ∧ w.u ≤ 10^19 ∧
  0 < w.s ∧ w.s^2 ≤ w.l ∧ w.u ≤ w.t^2 ∧ 200 ≤ w.H ∧ w.H ≤ 37500000000

def coefficient (H : ℕ) : ℕ := if H ≤ 50000000 then 5500000 else 6630000

/-- Residual budget after the contour and the actual weighted box errors. -/
def Band.room (w : Band) (xs : List ZeroBox) : ℚ :=
  47/50 - Omit.Offset.price w.s w.t w.H (coefficient w.H) 0 0 - debit w.H w.n xs

def Band.Tests (w : Band) (xs : List ZeroBox) : Prop :=
  Mesh w.l w.u w.H xs (w.room xs)

private theorem coefficient_bound {H : ℕ} (hp : 0 < H) (ht : H ≤ 40000000000) :
    ∃ L : ℝ, Real.log ((H:ℝ)+3) ≤ L ∧
      11/10 * Corridor.Offset.loss L + 8 ≤ (coefficient H:ℝ) := by
  by_cases h : H ≤ 50000000
  · rw [coefficient, ite_eq_left h]
    exact ⟨18, Corridor.Offset.log_small (by exact_mod_cast hp) (by exact_mod_cast h),
      by simpa only [Nat.cast_ofNat] using Corridor.Offset.small⟩
  · rw [coefficient, ite_eq_right h]
    exact ⟨25, Corridor.log_height (by exact_mod_cast hp) (by exact_mod_cast ht),
      by simpa only [Nat.cast_ofNat] using Corridor.Offset.large⟩

theorem Band.balance (w : Band) (xs : List ZeroBox) :
    Corridor.Offset.contour w.s w.t w.H (coefficient w.H) +
      (debit w.H w.n xs:ℝ) + (w.room xs:ℝ) = 47/50 := by
  unfold Band.room Omit.Offset.price Corridor.Offset.contour
  push_cast
  ring

theorem Band.sound {w : Band} {xs : List ZeroBox} (h : w.Admissible)
    (ready : Ready w.H w.n xs) (samples : w.Tests xs) : PsiBoundOn w.l w.u := by
  obtain ⟨hl,_,hu,hp,hs,ht,hh,hm⟩ := h
  have hmax : w.H ≤ 40000000000 := by omega
  obtain ⟨L,hL,hC⟩ := coefficient_bound (by omega : 0 < w.H) hmax
  exact Omit.Offset.region hl hu hp hs ht hh hmax hL hC (w.balance xs).le
    (ready.bounded hh)
    (Mesh.sound samples ready.valid (by omega) (by omega) hm)

end Psi094.Final
