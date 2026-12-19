import Direct300.Schedule

namespace Direct300.S7296

def slice : Slice := ⟨25275721009, 25279029176, 84941429198, 84953073150, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206761 := by decide +kernel

def plan : Schedule 25275721009 25279029176 84941429198 84953073150 :=
  .leaf slice bounds.1

end Direct300.S7296
