import Buthe.StageTwo.RealAddition

namespace Buthe.StageTwo.PosRat

private theorem assoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ _ ih => rw [Nat.mul_succ,Nat.mul_succ b _,Nat.mul_add,ih]

private theorem swap (u v w : Nat) : u*(v*w)=v*(u*w) := by
  rw [←assoc,Nat.mul_comm u v,assoc]

/-- Projections from equal rational sums. Positivity avoids truncating any difference. -/
private theorem natCancel {a b : Nat} (c : Nat) (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem dist (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem add_cancel_le {a b : PosRat} (c : PosRat) (h : a.add c ≤ b.add c) : a ≤ b := by
  change (a.num*c.den+c.num*a.den)*(b.den*c.den) ≤ (b.num*c.den+c.num*b.den)*(a.den*c.den) at h
  rw [dist,dist (b.num*c.den)] at h
  have factor (k x y z : Nat) : k*x*(y*z) = k*y*(x*z) := by
    rw [assoc,swap x y z,←assoc]
  rw [factor a.num c.den b.den c.den, factor b.num c.den a.den c.den,
    factor c.num a.den b.den c.den] at h
  have m := natCancel _ h
  exact Nat.le_of_mul_le_mul_right m (Nat.mul_pos c.positive c.positive)

theorem zero_le (a : PosRat) : zero ≤ a := by
  change 0*_ ≤ _
  rw [Nat.zero_mul]
  exact Nat.zero_le _

theorem le_add (a b : PosRat) : a ≤ a.add b :=
  le_trans (add_zero a).2 (add_mono (le_refl _) (zero_le _))

/-- Increasing a positive denominator decreases the reciprocal. -/
theorem unit_falls {m n : Nat} (mp : 0 < m) (np : 0 < n) (h : m ≤ n) :
    (⟨1,n,np⟩ : PosRat) ≤ (⟨1,m,mp⟩ : PosRat) := by
  change 1*m ≤ 1*n
  exact Nat.mul_le_mul_left _ h

/-- With a sufficiently fine input precision, multiplication by any fixed
    rational scale fits a prescribed absolute error. -/
theorem scaled_epsilon (c : PosRat) (q : Nat) (qp : 0 < q) :
    ∃ d : Nat, ∃ dp : 0 < d, c.mul ⟨1,d,dp⟩ ≤ (⟨1,q,qp⟩ : PosRat) := by
  let d := c.num*q+1
  refine ⟨d,Nat.succ_pos _,?_⟩
  change (c.num*1)*q ≤ 1*(c.den*d)
  rw [Nat.mul_one,Nat.one_mul]
  have hd := Nat.mul_le_mul_right d c.positive
  rw [Nat.one_mul] at hd
  exact Nat.le_trans (Nat.le_succ _) hd

/-- A product of sums distributes through a common scale, in both directions
    of the unreduced rational setoid. -/
theorem mul_add_same (a b c : PosRat) :
    ((a.mul b).add (a.mul c)).Same (a.mul (b.add c)) := by
  have expand (x y z w : Nat) : x*y*(z*w) = x*z*(y*w) := by
    rw [assoc x y (z*w),swap y z w,←assoc]
  have term (x y d : Nat) : (a.num*x)*(a.den*y)*(a.den*d) =
      (a.num*(a.den*a.den))*(x*y*d) := by
    rw [expand a.num x a.den y, expand (a.num*a.den) (x*y) a.den d,assoc a.num a.den a.den]
  have key : ((a.num*b.num)*(a.den*c.den)+(a.num*c.num)*(a.den*b.den))*(a.den*(b.den*c.den)) =
      (a.num*(b.num*c.den+c.num*b.den))*((a.den*b.den)*(a.den*c.den)) := by
    rw [dist,term,term,←Nat.mul_add,←dist,expand a.den b.den a.den c.den,expand a.num]
  exact ⟨Nat.le_of_eq key,Nat.le_of_eq key.symm⟩

theorem mul_comm (a b : PosRat) : (a.mul b).Same (b.mul a) := by
  have e : (a.num*b.num)*(b.den*a.den) = (b.num*a.num)*(a.den*b.den) := by
    rw [Nat.mul_comm a.num b.num,Nat.mul_comm b.den a.den]
  exact ⟨Nat.le_of_eq e,Nat.le_of_eq e.symm⟩

end Buthe.StageTwo.PosRat

namespace Buthe.StageTwo.EnclosedReal

/-- Multiplication by a nonnegative rational on actual interval-real names.
    The required input precision is derived from the scale. -/
def scale (c : PosRat) (x : EnclosedReal) : EnclosedReal where
  ball := fun k =>
    ⟨c.mul (x.ball k).lower,c.mul (x.ball k).upper,PosRat.mul_mono (PosRat.le_refl c) (x.ball k).valid⟩
  nestedLower := fun k => PosRat.mul_mono (PosRat.le_refl c) (x.nestedLower k)
  nestedUpper := fun k => PosRat.mul_mono (PosRat.le_refl c) (x.nestedUpper k)
  tight := by
    intro q qp
    obtain ⟨d,dp,small⟩ := PosRat.scaled_epsilon c q qp
    obtain ⟨k,h⟩ := x.tight d dp
    have rhs := PosRat.mul_add_same c (x.ball k).lower (⟨1,d,dp⟩ : PosRat)
    exact ⟨k,PosRat.le_trans (PosRat.mul_mono (PosRat.le_refl c) h)
      (PosRat.le_trans rhs.2 (PosRat.add_mono (PosRat.le_refl _) small))⟩

theorem scale_respects {a b : PosRat} {x y : EnclosedReal} (ab : a.Same b) (xy : x.Same y) :
    (scale a x).Same (scale b y) := fun i j =>
  ⟨PosRat.mul_mono ab.1 (xy i j).1, PosRat.mul_mono ab.2 (xy i j).2⟩

end Buthe.StageTwo.EnclosedReal
