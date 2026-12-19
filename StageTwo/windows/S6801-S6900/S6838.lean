import Direct300.Schedule

namespace Direct300.S6838

def slice : Slice := ⟨23758474592, 23761792044, 79608500370, 79620144319, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207341 := by decide +kernel

def plan : Schedule 23758474592 23761792044 79608500370 79620144319 :=
  .leaf slice bounds.1

end Direct300.S6838
