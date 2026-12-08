import Buthe.StageTwo.PositiveRational

namespace Buthe.StageTwo

/-- Closed enclosure with ordered, exact nonnegative rational endpoints. -/
structure RationalBall where
  lower : PosRat
  upper : PosRat
  valid : lower ≤ upper

namespace RationalBall

def add (x y : RationalBall) : RationalBall :=
  ⟨x.lower.add y.lower, x.upper.add y.upper, PosRat.add_mono x.valid y.valid⟩

def mul (x y : RationalBall) : RationalBall :=
  ⟨x.lower.mul y.lower, x.upper.mul y.upper, PosRat.mul_mono x.valid y.valid⟩

def Contains (x : RationalBall) (v : PosRat) : Prop := x.lower ≤ v ∧ v ≤ x.upper

theorem add_correct {x y : RationalBall} {a b : PosRat} (xa : x.Contains a) (yb : y.Contains b) :
    (x.add y).Contains (a.add b) :=
  ⟨PosRat.add_mono xa.1 yb.1, PosRat.add_mono xa.2 yb.2⟩

theorem mul_correct {x y : RationalBall} {a b : PosRat} (xa : x.Contains a) (yb : y.Contains b) :
    (x.mul y).Contains (a.mul b) :=
  ⟨PosRat.mul_mono xa.1 yb.1, PosRat.mul_mono xa.2 yb.2⟩

def inv (x : RationalBall) (lowerPos : 0 < x.lower.num) (upperPos : 0 < x.upper.num) :
    RationalBall :=
  ⟨x.upper.inv upperPos, x.lower.inv lowerPos, PosRat.inv_antitone lowerPos upperPos x.valid⟩

theorem inv_correct {x : RationalBall} {a : PosRat} (xa : x.Contains a)
    (lo : 0 < x.lower.num) (hi : 0 < x.upper.num) (pos : 0 < a.num) :
    (x.inv lo hi).Contains (a.inv pos) :=
  ⟨PosRat.inv_antitone pos hi xa.2,PosRat.inv_antitone lo pos xa.1⟩

def Horner (arg : RationalBall) : List RationalBall → RationalBall
  | [] => ⟨PosRat.zero,PosRat.zero,PosRat.le_refl _⟩
  | c :: cs => c.add (arg.mul (Horner arg cs))

inductive ContainsList : List RationalBall → List PosRat → Prop where
  | nil : ContainsList [] []
  | cons {x : RationalBall} {a : PosRat} {xs as} :
    x.Contains a → ContainsList xs as → ContainsList (x::xs) (a::as)

theorem horner_correct (arg : RationalBall) (x : PosRat) (hx : arg.Contains x)
    {boxes : List RationalBall} {coeffs : List PosRat} (ok : ContainsList boxes coeffs) :
    (Horner arg boxes).Contains (PosRat.horner x coeffs) := by
  induction ok with
  | nil => exact ⟨PosRat.le_refl _, PosRat.le_refl _⟩
  | cons h _ ih => exact add_correct h (mul_correct hx ih)

end RationalBall
end Buthe.StageTwo
