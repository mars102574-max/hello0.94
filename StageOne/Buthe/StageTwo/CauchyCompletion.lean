import Buthe.StageTwo.SeriesLimit

namespace Buthe.StageTwo.EnclosedReal

/-- Two interval names overlap at all pairs of precisions. The overlap at
    different precisions matters when the real is a diagonal limit. -/
def Same (a b : EnclosedReal) : Prop :=
  ∀ i j, (a.ball i).lower ≤ (b.ball j).upper ∧ (b.ball j).lower ≤ (a.ball i).upper

private theorem lower_later (x : EnclosedReal) {i j : Nat} (h : i ≤ j) :
    (x.ball i).lower ≤ (x.ball j).lower := by
  induction h with
  | refl => exact PosRat.le_refl _
  | step _ ih => exact PosRat.le_trans ih (x.nestedLower _)

private theorem upper_later (x : EnclosedReal) {i j : Nat} (h : i ≤ j) :
    (x.ball j).upper ≤ (x.ball i).upper := by
  induction h with
  | refl => exact PosRat.le_refl _
  | step _ ih => exact PosRat.le_trans (x.nestedUpper _) ih

theorem cross_le (x : EnclosedReal) (i j : Nat) : (x.ball i).lower ≤ (x.ball j).upper := by
  have im : i ≤ i+j := Nat.le_add_right i j
  have jm : j ≤ i+j := Nat.le_add_left j i
  exact PosRat.le_trans (lower_later x im) (PosRat.le_trans (x.ball (i+j)).valid (upper_later x jm))

theorem same_refl (x : EnclosedReal) : x.Same x :=
  fun i j => ⟨cross_le x i j,cross_le x j i⟩

theorem same_symm {x y : EnclosedReal} (h : x.Same y) : y.Same x :=
  fun i j => ⟨(h j i).2,(h j i).1⟩

private theorem overlap_through {a b c : EnclosedReal} (ab : a.Same b) (bc : b.Same c) (i j : Nat) :
    (a.ball i).lower ≤ (c.ball j).upper := by
  apply PosRat.le_of_all_eps
  intro q qp
  obtain ⟨n,tight⟩ := b.tight q qp
  exact PosRat.le_trans (ab i n).1 (PosRat.le_trans tight
    (PosRat.add_mono (bc n j).1 (PosRat.le_refl _)))

theorem same_trans {a b c : EnclosedReal} (ab : a.Same b) (bc : b.Same c) : a.Same c :=
  fun i j => ⟨overlap_through ab bc i j,overlap_through (same_symm bc) (same_symm ab) j i⟩

def setoid : Setoid EnclosedReal where
  r := Same
  iseqv := ⟨same_refl,same_symm,same_trans⟩

/-- Every nested sequence of rational balls with a shrinking-width modulus
    has a real contained in every ball; any two such names are equivalent. -/
theorem nested_intersection (balls : Nat → RationalBall)
    (lo : ∀ n, (balls n).lower ≤ (balls (n+1)).lower)
    (hi : ∀ n, (balls (n+1)).upper ≤ (balls n).upper)
    (shrinks : ∀ q : Nat, (qp : 0 < q) → ∃ n,
      (balls n).upper ≤ (balls n).lower.add ⟨1,q,qp⟩) :
    ∃ x : EnclosedReal,
      (∀ n j, (balls n).lower ≤ (x.ball j).upper ∧ (x.ball j).lower ≤ (balls n).upper) ∧
      ∀ y : EnclosedReal, (∀ n j, (balls n).lower ≤ (y.ball j).upper ∧
        (y.ball j).lower ≤ (balls n).upper) → x.Same y := by
  let x : EnclosedReal := ⟨balls,lo,hi,shrinks⟩
  exact ⟨x,same_refl x,fun _ overlaps => overlaps⟩

end Buthe.StageTwo.EnclosedReal
