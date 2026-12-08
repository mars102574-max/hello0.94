import Buthe.StageTwo.EnclosedSeries
import Buthe.StageTwo.Logarithm

namespace Buthe.StageTwo.LogSeries

private def third : PosRat := ⟨1,3,by decide⟩
private def half : PosRat := ⟨1,2,by decide⟩
private def dyadic (k : Nat) : PosRat := ⟨1,2^k,Nat.pow_pos (by decide)⟩

private theorem term_le {z : PosRat} (small : z ≤ third) (k : Nat) :
    term z k ≤ dyadic (k+1) := by
  induction k with
  | zero =>
    have major := term_mono small 0
    exact PosRat.le_trans major (by decide +kernel)
  | succ k ih =>
    have ratio : z.mul z ≤ half :=
      PosRat.le_trans (PosRat.mul_mono small small) (by decide +kernel)
    have shrink : (dyadic (k+1)).mul half ≤ dyadic (k+2) := by
      change (1*1)*2^(k+1+1) ≤ 1*(2^(k+1)*2)
      rw [Nat.pow_succ]
      exact Nat.le_refl _
    exact PosRat.le_trans (ratio_step z k) (PosRat.le_trans (PosRat.mul_mono ih ratio) shrink)

/-- Convergence of the logarithm's positive odd series on [0,1/3],
    proved by a directed remainder 2^-k for every suffix. -/
def majorant (z : PosRat) (small : z ≤ (⟨1,3,by decide⟩ : PosRat)) : Geometric.Remainder (term z) where
  bound := dyadic
  next := fun k => by
    have split := (PosRat.add_halves (2^k) (Nat.pow_pos (by decide))).1
    have halfScale : 2^(k+1) = 2^k+2^k := by rw [Nat.pow_succ,Nat.mul_two]
    have bound : ((dyadic (k+1)).add (dyadic (k+1))) ≤ dyadic k := by
      change (1*2^(k+1)+1*2^(k+1))*2^k ≤ 1*(2^(k+1)*2^(k+1))
      rw [halfScale]
      exact split
    exact PosRat.le_trans (PosRat.add_mono (term_le small k) (PosRat.le_refl _)) bound
  shrinks := fun q _ => by
    refine ⟨q,?_⟩
    change 1*q ≤ 1*2^q
    rw [Nat.one_mul,Nat.one_mul]
    exact Nat.le_of_lt Nat.lt_two_pow_self

/-- The real log series in the coordinate z=(y-1)/(y+1).
    The two equal copies supply the factor 2 without a separate real product. -/
def value (z : PosRat) (small : z ≤ (⟨1,3,by decide⟩ : PosRat)) : EnclosedReal :=
  let halfLog := (majorant z small).limit
  halfLog.add halfLog

/-- For 1 ≤ y ≤ 2 the numerator and denominator of z are natural numbers.
    The unsimplified representation keeps the identity with the input visible. -/
def argument (y : PosRat) (_one : y.den ≤ y.num) : PosRat :=
  ⟨y.num-y.den, y.num+y.den, Nat.add_pos_right _ y.positive⟩

private theorem exactSub (a b : Nat) (h : a ≤ b) : b-a+a=b := by
  induction a generalizing b with
  | zero => exact rfl
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b =>
      have sub : (b+1)-(a+1) = b-a := Nat.succ_sub_succ b a
      rw [sub]
      exact congrArg Nat.succ (ih b (Nat.le_of_succ_le_succ h))

theorem argument_small (y : PosRat) (one : y.den ≤ y.num) (two : y.num ≤ y.den+y.den) :
    argument y one ≤ third := by
  let a := y.num-y.den
  have eq : a+y.den=y.num := exactSub _ _ one
  have lim : a ≤ y.den := by
    have h : a+y.den ≤ y.den+y.den := eq.symm ▸ two
    have cancel {m n : Nat} (k : Nat) (hk : m+k ≤ n+k) : m ≤ n := by
      induction k with
      | zero => exact hk
      | succ k ih => exact ih (Nat.le_of_succ_le_succ hk)
    exact cancel _ h
  change a*3 ≤ 1*(y.num+y.den)
  rw [Nat.one_mul, ←eq, Nat.mul_succ, Nat.mul_two]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) lim) lim

/-- A convergent real logarithm on [1,2], defined by its positive series.
    Its use as ζ input also requires the analytic identities for this log. -/
def onUnitInterval (y : PosRat) (one : y.den ≤ y.num) (two : y.num ≤ y.den+y.den) : EnclosedReal :=
  value (argument y one) (argument_small y one two)

/-- Every finite suffix beginning after z^11/11 obeys the original fixed
    error budget, now transferred to a bound on the actual logarithm series. -/
theorem halfLog_upper (z : PosRat) (small : z ≤ (⟨1,3,by decide⟩ : PosRat)) :
    (majorant z small).limit.AtMost ((approx z 6).add ⟨3,2*(13*3^13),by decide⟩) := by
  apply Geometric.Remainder.limit_upper (majorant z small) 6
  intro n
  have tail := stageOne_series_tail z small n
  exact PosRat.le_trans (Geometric.partialSum_split (term z) 6 n).1
    (PosRat.add_mono (PosRat.le_refl _) tail)

end Buthe.StageTwo.LogSeries
