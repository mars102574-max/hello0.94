import Buthe.StageTwo.CauchyCompletion

namespace Buthe.StageTwo.PosRat

private theorem natAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ _ ih => rw [Nat.mul_succ,Nat.mul_succ b _,Nat.mul_add,ih]

private theorem natDist (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

/-- Equality of both unreduced fraction fields gives setoid equality. -/
private theorem same_fields {x y : PosRat} (p : x.num=y.num) (q : x.den=y.den) : x.Same y := by
  have eq : x.num*y.den=y.num*x.den := by rw [p,q]
  exact ⟨Nat.le_of_eq eq,Nat.le_of_eq eq.symm⟩

theorem add_comm (a b : PosRat) : (a.add b).Same (b.add a) := by
  apply same_fields
  · exact Nat.add_comm _ _
  · exact Nat.mul_comm _ _

theorem add_assoc (a b c : PosRat) : ((a.add b).add c).Same (a.add (b.add c)) := by
  apply same_fields
  · change (a.num*b.den+b.num*a.den)*c.den + c.num*(a.den*b.den) =
      a.num*(b.den*c.den)+(b.num*c.den+c.num*b.den)*a.den
    rw [natDist, natDist (b.num*c.den) (c.num*b.den), Nat.add_assoc, natAssoc a.num]
    rw [natAssoc b.num a.den, natAssoc b.num c.den, Nat.mul_comm a.den c.den]
    rw [natAssoc c.num b.den a.den, Nat.mul_comm b.den a.den]
  · exact natAssoc ..

/-- Reorder the errors of two directed interval enclosures. -/
theorem add_pair (a b c d : PosRat) : ((a.add b).add (c.add d)).Same ((a.add c).add (b.add d)) := by
  have inner := same_trans (same_symm (add_assoc b c d))
    (same_trans (add_congr (add_comm b c) (same_refl _)) (add_assoc c b d))
  exact same_trans (add_assoc a b (c.add d))
    (same_trans (add_congr (same_refl _) inner) (same_symm (add_assoc a c (b.add d))))

private def unitFraction (q : Nat) (h : 0 < q) : PosRat := ⟨1,q,h⟩

theorem add_halves (q : Nat) (h : 0 < q) :
    let half := unitFraction (q+q) (Nat.add_pos_left h _)
    (half.add half).Same (unitFraction q h) := by
  change ((1*(q+q)+1*(q+q))*q ≤ 1*((q+q)*(q+q))) ∧ _
  have eq : (1*(q+q)+1*(q+q))*q=1*((q+q)*(q+q)) := by
    rw [Nat.one_mul, Nat.one_mul, natDist, Nat.mul_add]
  exact ⟨Nat.le_of_eq eq,Nat.le_of_eq eq.symm⟩

end Buthe.StageTwo.PosRat

namespace Buthe.StageTwo.EnclosedReal

/-- At any later precision a directed interval keeps the same width budget. -/
private theorem staysTight (x : EnclosedReal) {n m : Nat} {e : PosRat} (le : n ≤ m)
    (h : (x.ball n).upper ≤ (x.ball n).lower.add e) :
    (x.ball m).upper ≤ (x.ball m).lower.add e := by
  induction le with
  | refl => exact h
  | step h prev =>
    exact PosRat.le_trans (x.nestedUpper _) (PosRat.le_trans prev
      (PosRat.add_mono (x.nestedLower _) (PosRat.le_refl e)))

def add (x y : EnclosedReal) : EnclosedReal where
  ball := fun k => (x.ball k).add (y.ball k)
  nestedLower := fun k => PosRat.add_mono (x.nestedLower k) (y.nestedLower k)
  nestedUpper := fun k => PosRat.add_mono (x.nestedUpper k) (y.nestedUpper k)
  tight := by
    intro q pos
    have hp := Nat.add_pos_left pos q
    obtain ⟨i,hx⟩ := x.tight (q+q) hp
    obtain ⟨j,hy⟩ := y.tight (q+q) hp
    let n := i+j
    let e : PosRat := ⟨1,q+q,hp⟩
    have w₁ := staysTight x (Nat.le_add_right i j) hx
    have w₂ := staysTight y (Nat.le_add_left j i) hy
    have regroup :=  PosRat.add_pair (x.ball n).lower e (y.ball n).lower e
    exact ⟨n, PosRat.le_trans (PosRat.add_mono w₁ w₂) (PosRat.le_trans regroup.1
      (PosRat.add_mono (PosRat.le_refl _) (PosRat.add_halves q pos).1))⟩

theorem add_respects {a b c d : EnclosedReal} (ab : a.Same b) (cd : c.Same d) :
    (a.add c).Same (b.add d) := by
  intro i j
  exact ⟨PosRat.add_mono (ab i j).1 (cd i j).1, PosRat.add_mono (ab i j).2 (cd i j).2⟩

end Buthe.StageTwo.EnclosedReal
