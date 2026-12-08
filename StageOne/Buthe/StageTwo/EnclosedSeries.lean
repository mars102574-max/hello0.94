import Buthe.StageTwo.RealAddition
import Buthe.StageTwo.TailBound

namespace Buthe.StageTwo.Geometric

private theorem zero_le (x : PosRat) : PosRat.zero ≤ x := by
  change 0*_ ≤ _
  rw [Nat.zero_mul]
  exact Nat.zero_le _

/-- Monotonicity of the partial sums of an exact nonnegative series. -/
theorem partialSum_step (a : Nat → PosRat) (k : Nat) : partialSum a k ≤ partialSum a (k+1) :=
  PosRat.le_trans (PosRat.add_zero _).2 (PosRat.add_mono (PosRat.le_refl _) (zero_le (a k)))

theorem partialSum_monotone (a : Nat → PosRat) {k j : Nat} (h : k ≤ j) :
    partialSum a k ≤ partialSum a j := by
  induction h with
  | refl => exact PosRat.le_refl _
  | step _ ih => exact PosRat.le_trans ih (partialSum_step a _)

/-- Split a finite sum at its actual cutoff, preserving unreduced rationals. -/
theorem partialSum_split (a : Nat → PosRat) (k j : Nat) :
    (partialSum a (k+j)).Same ((partialSum a k).add (partialSum (fun i => a (k+i)) j)) := by
  induction j with
  | zero => exact (PosRat.add_zero _).symm
  | succ j ih =>
    exact PosRat.same_trans (PosRat.add_congr ih (PosRat.same_refl _)) (PosRat.add_assoc _ _ _)

/-- A remainder envelope certifies every successive partial sum and shrinks
    for any requested rational precision. -/
structure Remainder (a : Nat → PosRat) where
  bound : Nat → PosRat
  next : ∀ k, (a k).add (bound (k+1)) ≤ bound k
  shrinks : ∀ q : Nat, (h : 0 < q) → ∃ k, bound k ≤ ⟨1,q,h⟩

/-- Rational lower and upper approximations of the resulting real number. -/
def Remainder.limit {a : Nat → PosRat} (r : Remainder a) : EnclosedReal where
  ball := fun k => ⟨partialSum a k, (partialSum a k).add (r.bound k),
    PosRat.le_trans (PosRat.add_zero _).2 (PosRat.add_mono (PosRat.le_refl _) (zero_le _))⟩
  nestedLower := partialSum_step a
  nestedUpper := fun k =>
    PosRat.le_trans (PosRat.add_assoc (partialSum a k) (a k) (r.bound (k+1))).1
      (PosRat.add_mono (PosRat.le_refl _) (r.next k))
  tight := fun q h => by
    obtain ⟨k,small⟩ := r.shrinks q h
    exact ⟨k,PosRat.add_mono (PosRat.le_refl _) small⟩

/-- Enclosing every partial sum above a cutoff yields a bound on the
    constructed real, independent of where that cutoff occurs. -/
theorem Remainder.limit_upper {a : Nat → PosRat} (r : Remainder a) (cut : Nat) {b : PosRat}
    (h : ∀ n, partialSum a (cut+n) ≤ b) : r.limit.AtMost b := by
  intro k
  exact PosRat.le_trans (partialSum_monotone a (Nat.le_add_left k cut)) (h k)

end Buthe.StageTwo.Geometric
