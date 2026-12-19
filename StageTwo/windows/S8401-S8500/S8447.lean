import Direct300.Schedule

namespace Direct300.S8447

def slice : Slice := ⟨29071147190, 29074434562, 98343614965, 98355258915, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205461 := by decide +kernel

def plan : Schedule 29071147190 29074434562 98343614965 98355258915 :=
  .leaf slice bounds.1

end Direct300.S8447
