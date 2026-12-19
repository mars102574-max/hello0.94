import Direct300.Schedule

namespace Direct300.S7826

def slice : Slice := ⟨27026374264, 27029672444, 91112722383, 91124366332, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206137 := by decide +kernel

def plan : Schedule 27026374264 27029672444 91112722383 91124366332 :=
  .leaf slice bounds.1

end Direct300.S7826
