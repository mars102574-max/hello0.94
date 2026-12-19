import Direct300.Schedule

namespace Direct300.S9149

def slice : Slice := ⟨31374890862, 31378167008, 106517667449, 106529311398, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204760 := by decide +kernel

def plan : Schedule 31374890862 31378167008 106517667449 106529311398 :=
  .leaf slice bounds.1

end Direct300.S9149
