import Buthe.StageTwo.EnclosedSeries
import Buthe.StageTwo.ExpTail

namespace Buthe.StageTwo.ExpSeries

/-- Work on [0,1]. After the first term the Taylor terms decrease at least
    geometrically, so 2^-k encloses the tail after including terms up to k+1. -/
private def dyadic (k : Nat) : PosRat := ⟨1,2^k,Nat.pow_pos (by decide)⟩
private def half : PosRat := ⟨1,2,by decide⟩

private theorem next_dyadic (k : Nat) : ((dyadic k).mul half).Same (dyadic (k+1)) := by
  have eq : (1*1)*2^(k+1)=1*((2^k)*2) := by rw [Nat.pow_succ]
  exact ⟨Nat.le_of_eq eq,Nat.le_of_eq eq.symm⟩

private theorem upper_term (x : PosRat) (small : x ≤ PosRat.one) (k : Nat) :
    term x (k+1) ≤ dyadic k := by
  induction k with
  | zero =>
    have p := PosRat.mul_mono (PosRat.mul_mono (PosRat.le_refl PosRat.one) small)
      (PosRat.le_refl PosRat.one)
    exact PosRat.le_trans p (PosRat.le_refl _)
  | succ k ih =>
    have frac : recip (k+1) ≤ half := recip_falls (Nat.succ_le_succ (Nat.zero_le k))
    have ratio : x.mul (recip (k+1)) ≤ half :=
      PosRat.le_trans (PosRat.mul_mono small frac) (PosRat.one_mul _).1
    exact PosRat.le_trans (PosRat.mul_assoc _ _ _).1
      (PosRat.le_trans (PosRat.mul_mono ih ratio) (next_dyadic k).1)

private theorem pair_dyadic (k : Nat) : ((dyadic (k+1)).add (dyadic (k+1))).Same (dyadic k) := by
  have eq : 2^(k+1) = (2^k)+(2^k) := by rw [Nat.pow_succ,Nat.mul_two]
  have doubled := PosRat.add_halves (2^k) (Nat.pow_pos (by decide))
  change ((1*2^(k+1)+1*2^(k+1))*2^k ≤ 1*(2^(k+1)*2^(k+1))) ∧ _
  constructor
  · rw [eq]
    exact doubled.1
  · change 1*(2^(k+1)*2^(k+1)) ≤ (1*2^(k+1)+1*2^(k+1))*2^k
    rw [eq]
    exact doubled.2

/-- A convergent remainder for the sum starting at the second Taylor term.
    At cutoff k the next term is x^(k+2)/(k+2)!. -/
def majorant (x : PosRat) (small : x ≤ PosRat.one) :
    Geometric.Remainder (fun k => term x (k+2)) where
  bound := dyadic
  next := fun k => PosRat.le_trans
    (PosRat.add_mono (upper_term x small (k+1)) (PosRat.le_refl (dyadic (k+1))))
    (pair_dyadic k).1
  shrinks := fun q qp => by
    refine ⟨q, ?_⟩
    change 1*q ≤ 1*2^q
    rw [Nat.one_mul, Nat.one_mul]
    exact Nat.le_of_lt Nat.lt_two_pow_self

/-- Point embedding for an exact nonnegative rational. -/
def embed (x : PosRat) : EnclosedReal where
  ball := fun _ => ⟨x,x,PosRat.le_refl _⟩
  nestedLower := fun _ => PosRat.le_refl _
  nestedUpper := fun _ => PosRat.le_refl _
  tight := fun q h => by
    refine ⟨0,PosRat.le_trans (PosRat.add_zero _).2 (PosRat.add_mono (PosRat.le_refl _) ?_)⟩
    change 0*q ≤ _
    rw [Nat.zero_mul]
    exact Nat.zero_le _

/-- The real defined by the complete exponential Taylor series, for a
    rational argument in [0,1]. Its leading two terms are exactly 1 + x. -/
def value (x : PosRat) (unit : x ≤ PosRat.one) : EnclosedReal :=
  (embed (PosRat.one.add x)).add (majorant x unit).limit

/-- A named partial sum of the defining Taylor series. -/
def approximant (x : PosRat) (k : Nat) : PosRat :=
  (PosRat.one.add x).add (Geometric.partialSum (fun j => term x (j+2)) k)

theorem approximant_in_ball (x : PosRat) (small : x ≤ PosRat.one) (k : Nat) :
    ((value x small).ball k).Contains (approximant x k) :=
  ⟨PosRat.le_refl _,((value x small).ball k).valid⟩

end Buthe.StageTwo.ExpSeries
