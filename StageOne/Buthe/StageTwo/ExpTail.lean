import Buthe.StageTwo.TailBound

namespace Buthe.StageTwo.ExpSeries
open Geometric

/-- Recurrence for nonnegative terms x^k/k!. The Taylor coefficients are
    computed by a rational reciprocal with a manifestly positive denominator. -/
def recip (k : Nat) : PosRat := ⟨1,k+1,Nat.succ_pos _⟩

def term (x : PosRat) : Nat → PosRat
  | 0 => PosRat.one
  | k+1 => ((term x k).mul x).mul (recip k)

theorem recip_falls {m n : Nat} (mn : m ≤ n) : recip n ≤ recip m := by
  change 1*(m+1) ≤ 1*(n+1)
  rw [Nat.one_mul, Nat.one_mul]
  exact Nat.succ_le_succ mn

/-- Every finite omitted exponential sum is enclosed using a ratio certified
    once at the cutoff; the later denominators only grow. -/
theorem omitted_upper (x : PosRat) (p gap : Nat) (gp : 0 < gap) (cut n : Nat)
    (ratio : x.mul (recip cut) ≤
      (⟨p,p+gap,Nat.lt_of_lt_of_le gp (Nat.le_add_left _ _)⟩ : PosRat)) :
    partialSum (fun k => term x (cut+k)) n ≤
      (term x cut).mul (⟨p+gap,gap,gp⟩ : PosRat) := by
  apply series_tail p gap gp _ _ (PosRat.le_refl _)
  intro k
  have later := recip_falls (Nat.le_add_right cut k)
  have stable := PosRat.le_trans (PosRat.mul_mono (PosRat.le_refl x) later) ratio
  exact PosRat.le_trans (PosRat.mul_assoc _ _ _).1
    (PosRat.mul_mono (PosRat.le_refl _) stable)

/-- A single rational comparison suffices to bound the tail by a proposed
    error budget at every finite truncation. -/
theorem within_budget (x : PosRat) (p gap : Nat) (gp : 0 < gap) (cut : Nat) (budget : PosRat)
    (ratio : x.mul (recip cut) ≤
      (⟨p,p+gap,Nat.lt_of_lt_of_le gp (Nat.le_add_left _ _)⟩ : PosRat))
    (small : (term x cut).mul (⟨p+gap,gap,gp⟩ : PosRat) ≤ budget) :
    ∀ n, partialSum (fun k => term x (cut+k)) n ≤ budget :=
  fun n => PosRat.le_trans (omitted_upper x p gap gp cut n ratio) small

end Buthe.StageTwo.ExpSeries
