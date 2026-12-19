import Direct300.Schedule

namespace Direct300.S8556

def slice : Slice := ⟨29429372873, 29432658437, 99612805449, 99624449399, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205348 := by decide +kernel

def plan : Schedule 29429372873 29432658437 99612805449 99624449399 :=
  .leaf slice bounds.1

end Direct300.S8556
