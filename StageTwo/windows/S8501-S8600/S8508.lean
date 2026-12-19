import Direct300.Schedule

namespace Direct300.S8508

def slice : Slice := ⟨29271646391, 29274932748, 99053895878, 99065539827, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205398 := by decide +kernel

def plan : Schedule 29271646391 29274932748 99053895878 99065539827 :=
  .leaf slice bounds.1

end Direct300.S8508
