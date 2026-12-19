import Direct300.Schedule

namespace Direct300.S6714

def slice : Slice := ⟨23346946671, 23350266754, 78164650643, 78176294594, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207506 := by decide +kernel

def plan : Schedule 23346946671 23350266754 78164650643 78176294594 :=
  .leaf slice bounds.1

end Direct300.S6714
