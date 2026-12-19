import Direct300.Schedule

namespace Direct300.S9225

def slice : Slice := ⟨31623834447, 31627109434, 107402607603, 107414251551, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204687 := by decide +kernel

def plan : Schedule 31623834447 31627109434 107402607603 107414251551 :=
  .leaf slice bounds.1

end Direct300.S9225
