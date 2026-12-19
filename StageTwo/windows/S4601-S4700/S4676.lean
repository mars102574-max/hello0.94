import Direct300.Schedule

namespace Direct300.S4676

def slice : Slice := ⟨16530259495, 16533632422, 54434281755, 54445925704, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210808 := by decide +kernel

def plan : Schedule 16530259495 16533632422 54434281755 54445925704 :=
  .leaf slice bounds.1

end Direct300.S4676
