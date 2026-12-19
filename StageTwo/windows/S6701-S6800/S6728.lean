import Direct300.Schedule

namespace Direct300.S6728

def slice : Slice := ⟨23393425878, 23396745661, 78327665938, 78339309887, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207487 := by decide +kernel

def plan : Schedule 23393425878 23396745661 78327665938 78339309887 :=
  .leaf slice bounds.1

end Direct300.S6728
