import Buthe.StageTwo.Geometric
import Buthe.StageTwo.PositiveRational

namespace Buthe.StageTwo.Geometric

/-- Exact finite rational sum of powers of p/q, written with a nonzero
    denominator q^n. The n=0 case is exactly zero. -/
def sum (p q : Nat) (qpos : 0 < q) (n : Nat) : PosRat :=
  ⟨q * numerator p q n, q^n, Nat.pow_pos qpos⟩

private theorem mulAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b c, Nat.mul_add, ih]

private theorem mulDist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

/-- Cleared common-denominator addition used when appending one power. -/
private theorem addStep (q a b d : Nat) :
    (q*(q*a+b))*(d*d) = ((q*a)*d+b*d)*(d*q) := by
  rw [←mulDist, mulAssoc (q*a+b) d (d*q), Nat.mul_comm d q]
  rw [Nat.mul_comm q (q*a+b), mulAssoc]
  rw [←mulAssoc q d d, Nat.mul_comm q d, mulAssoc]
  rw [Nat.mul_comm q d]

theorem sum_succ (p q : Nat) (h : 0 < q) (n : Nat) :
    (sum p q h (n+1)).Same ((sum p q h n).add ((⟨p,q,h⟩ : PosRat).pow n)) := by
  have eq : (q*numerator p q (n+1))*(q^n*q^n) =
      ((q*numerator p q n)*(q^n)+p^n*(q^n))*q^(n+1) := by
    rw [Nat.pow_succ]
    exact addStep q (numerator p q n) (p^n) (q^n)
  exact ⟨Nat.le_of_eq eq, Nat.le_of_eq eq.symm⟩

/-- If q = p+gap, the finite sum is at most q/gap as a rational number. -/
theorem sum_upper (p gap : Nat) (gpos : 0 < gap) (n : Nat) :
    sum p (p+gap) (Nat.lt_of_lt_of_le gpos (Nat.le_add_left _ _)) n ≤
    (⟨p+gap, gap, gpos⟩ : PosRat) := by
  let q := p+gap
  have bound := scaled_upper p gap n q
  change (q*numerator p q n)*gap ≤ q*q^n
  rw [mulAssoc, Nat.mul_comm (numerator p q n) gap]
  exact bound
/-- Multiply the geometric bound by a verified first-term bound. This applies
    at any cutoff and gives an upper enclosure for every finite tail length. -/
theorem weighted_tail (p gap : Nat) (gpos : 0 < gap) (n : Nat) (a : PosRat) :
    a.mul (sum p (p+gap) (Nat.lt_of_lt_of_le gpos (Nat.le_add_left _ _)) n) ≤
      a.mul (⟨p+gap, gap, gpos⟩ : PosRat) :=
  PosRat.mul_mono (PosRat.le_refl a) (sum_upper p gap gpos n)

def partialSum (terms : Nat → PosRat) : Nat → PosRat
  | 0 => .zero
  | n+1 => (partialSum terms n).add (terms n)

/-- Bound every finite tail directly from its first-term bound and a proved
    step ratio. All thresholds can be checked with integer arithmetic. -/
theorem series_tail (p gap : Nat) (gpos : 0 < gap) (a : PosRat) (terms : Nat → PosRat)
    (start : terms 0 ≤ a)
    (step : ∀ k, terms (k+1) ≤ (terms k).mul
      ⟨p,p+gap,Nat.lt_of_lt_of_le gpos (Nat.le_add_left _ _)⟩) (n : Nat) :
    partialSum terms n ≤ a.mul (⟨p+gap,gap,gpos⟩ : PosRat) := by
  let q := p+gap
  have qp : 0 < q := Nat.lt_of_lt_of_le gpos (Nat.le_add_left _ _)
  let r : PosRat := ⟨p,q,qp⟩
  have acc (k : Nat) : terms k ≤ a.mul (r.pow k) ∧ partialSum terms k ≤ a.mul (sum p q qp k) := by
    induction k with
    | zero =>
      constructor
      · have unit : a ≤ a.mul PosRat.one := by
          change a.num*(a.den*1) ≤ (a.num*1)*a.den
          rw [Nat.mul_one, Nat.mul_one]; exact Nat.le_refl _
        exact PosRat.le_trans start unit
      · change 0*_ ≤ _
        rw [Nat.zero_mul]
        exact Nat.zero_le _
    | succ k ih =>
      constructor
      · have bound := PosRat.mul_mono ih.1 (PosRat.le_refl r)
        have assoc := (PosRat.mul_assoc a (r.pow k) r).1
        have recur := PosRat.mul_mono (PosRat.le_refl a) (PosRat.pow_succ r k).2
        exact PosRat.le_trans (step k) (PosRat.le_trans bound (PosRat.le_trans assoc recur))
      · have addBound := PosRat.add_mono ih.2 ih.1
        have factor := PosRat.weighted_add_mono a (sum p q qp k) (r.pow k)
          (sum p q qp (k+1)) (sum_succ p q qp k).2
        exact PosRat.le_trans addBound factor
  exact PosRat.le_trans (acc n).2 (weighted_tail p gap gpos n a)

end Buthe.StageTwo.Geometric
