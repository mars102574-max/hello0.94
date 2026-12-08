import Buthe.StageTwo.TailBound

namespace Buthe.StageTwo.LogSeries
open Geometric

/-- Coefficients of atanh(z) = z + z^3/3 + z^5/5 + ...
    The implementation works with nonnegative z; negative arguments can use
    odd symmetry after the analytic bridge is proved. -/
def reciprocalOdd (k : Nat) : PosRat := ⟨1,2*k+1,Nat.succ_pos _⟩

def term (z : PosRat) (k : Nat) : PosRat := (z.pow (2*k+1)).mul (reciprocalOdd k)

private theorem odd_next (k : Nat) : 2*(k+1)+1 = (2*k+1)+1+1 := by
  rw [Nat.mul_succ]

private theorem next_power (z : PosRat) (k : Nat) :
    (z.pow (2*(k+1)+1)).Same ((z.pow (2*k+1)).mul (z.mul z)) := by
  rw [odd_next]
  exact PosRat.same_trans (PosRat.pow_succ _ _)
    (PosRat.same_trans (PosRat.mul_congr (PosRat.pow_succ _ _) (PosRat.same_refl z))
      (PosRat.mul_assoc _ _ _))

private theorem mul_comm (a b : PosRat) : (a.mul b).Same (b.mul a) := by
  have eq : a.num*b.num*(b.den*a.den) = b.num*a.num*(a.den*b.den) := by
    rw [Nat.mul_comm a.num b.num, Nat.mul_comm a.den b.den]
  exact ⟨Nat.le_of_eq eq,Nat.le_of_eq eq.symm⟩

theorem ratio_step (z : PosRat) (k : Nat) :
    term z (k+1) ≤ (term z k).mul (z.mul z) := by
  have fall : reciprocalOdd (k+1) ≤ reciprocalOdd k := by
    change 1*(2*k+1) ≤ 1*(2*(k+1)+1)
    rw [Nat.one_mul, Nat.one_mul]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.le_succ k))
  have first := PosRat.mul_mono (next_power z k).1 fall
  have shift := PosRat.same_trans (PosRat.mul_assoc (z.pow (2*k+1)) (z.mul z) (reciprocalOdd k))
    (PosRat.same_trans (PosRat.mul_congr (PosRat.same_refl _) (mul_comm _ _)) (PosRat.same_symm (PosRat.mul_assoc _ _ _)))
  exact PosRat.le_trans first shift.1

/-- A ratio bounded away from 1 gives an error bound for every finite
    tail of the odd series. Doubling this series gives the real logarithm
    after its analytic identity with log((1+z)/(1-z)) is established. -/
theorem within_budget (z : PosRat) (p gap : Nat) (gp : 0 < gap) (cut : Nat) (budget : PosRat)
    (ratio : z.mul z ≤ (⟨p,p+gap,Nat.lt_of_lt_of_le gp (Nat.le_add_left _ _)⟩ : PosRat))
    (small : (term z cut).mul (⟨p+gap,gap,gp⟩ : PosRat) ≤ budget) :
    ∀ n, partialSum (fun k => term z (cut+k)) n ≤ budget := by
  intro n
  apply PosRat.le_trans _ small
  apply series_tail p gap gp _ _ (PosRat.le_refl _)
  intro k
  exact PosRat.le_trans (ratio_step z _) (PosRat.mul_mono (PosRat.le_refl _) ratio)

end Buthe.StageTwo.LogSeries
