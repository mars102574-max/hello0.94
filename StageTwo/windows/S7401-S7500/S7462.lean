import Direct300.Schedule

namespace Direct300.S7462

def slice : Slice := ⟨25824610728, 25827915684, 86874324801, 86885968750, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206560 := by decide +kernel

def plan : Schedule 25824610728 25827915684 86874324801 86885968750 :=
  .leaf slice bounds.1

end Direct300.S7462
