import Buthe.StageTwo.SeriesInterval

namespace Buthe.StageTwo

private theorem distRight (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

/-- Strict separation in the nonnegative rational setoid. -/
def PosRat.Strict (a b : PosRat) : Prop := a.num*b.den < b.num*a.den

/-- Comparison up to every positive natural-denominator resolution is exact.
    One deliberately chosen resolution, 1/(2 a.den b.den), separates unequal
    rationals. No quotient, real-number axioms or completeness are needed. -/
theorem PosRat.le_of_all_eps {a b : PosRat}
    (h : ∀ q : Nat, (qp : 0 < q) → a ≤ b.add ⟨1,q,qp⟩) : a ≤ b := by
  let d := a.den*b.den
  let q := d+1
  have qp : 0 < q := Nat.succ_pos _
  have near := h q qp
  change a.num*(b.den*q) ≤ (b.num*q + 1*b.den)*a.den at near
  have assoc (x y z : Nat) : x*y*z=x*(y*z) := by
    induction z with
    | zero => rfl
    | succ z ih => rw [Nat.mul_succ,Nat.mul_succ y z,Nat.mul_add,ih]
  rw [←assoc,distRight,Nat.one_mul,assoc b.num q a.den,Nat.mul_comm q a.den,←assoc b.num a.den q,
    Nat.mul_comm b.den a.den] at near
  apply Nat.le_of_not_gt
  intro gap
  have big := Nat.mul_le_mul_right q (Nat.succ_le_of_lt gap)
  rw [Nat.succ_mul] at big
  have chain := Nat.le_trans big near
  exact Nat.not_succ_le_self (b.num*a.den*q+d) chain

/-- A nonnegative real presented by lower and upper rational sequences. The
    last field gives arbitrarily tight enclosures; no fixed working precision
    is part of the mathematical value. -/
structure EnclosedReal where
  ball : Nat → RationalBall
  nestedLower : ∀ n, (ball n).lower ≤ (ball (n+1)).lower
  nestedUpper : ∀ n, (ball (n+1)).upper ≤ (ball n).upper
  tight : ∀ q : Nat, (qp : 0 < q) → ∃ n,
    (ball n).upper ≤ (ball n).lower.add ⟨1,q,qp⟩

/-- Closed upper cut: every lower approximation of the real is below b. -/
def EnclosedReal.AtMost (x : EnclosedReal) (b : PosRat) : Prop :=
  ∀ k, (x.ball k).lower ≤ b

/-- One-sided convergence suffices to transfer a uniform bound on a sequence.
    This requires approximating each lower endpoint of the same real value. -/
theorem EnclosedReal.limit_below {x : EnclosedReal} {bound : PosRat} {s : Nat → PosRat}
    (finite : ∀ n, s n ≤ bound)
    (approx : ∀ k q : Nat, (qp : 0 < q) → ∃ n, (x.ball k).lower ≤ (s n).add ⟨1,q,qp⟩) :
    x.AtMost bound := by
  intro k
  apply PosRat.le_of_all_eps
  intro q qp
  obtain ⟨n,hn⟩ := approx k q qp
  exact PosRat.le_trans hn (PosRat.add_mono (finite n) (PosRat.le_refl _))

end Buthe.StageTwo
