import Direct300.Schedule

namespace Direct300.S4677

def slice : Slice := ⟨16533632422, 16537005317, 54445925704, 54457569653, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210806 := by decide +kernel

def plan : Schedule 16533632422 16537005317 54445925704 54457569653 :=
  .leaf slice bounds.1

end Direct300.S4677
