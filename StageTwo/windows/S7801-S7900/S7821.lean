import Direct300.Schedule

namespace Direct300.S7821

def slice : Slice := ⟨27009883093, 27013181364, 91054502636, 91066146587, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206142 := by decide +kernel

def plan : Schedule 27009883093 27013181364 91054502636 91066146587 :=
  .leaf slice bounds.1

end Direct300.S7821
