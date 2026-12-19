import Direct300.Schedule

namespace Direct300.S0360

def slice : Slice := ⟨1440597923, 1444403475, 4184431112, 4196091376, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 237847 := by decide +kernel

def plan : Schedule 1440597923 1444403475 4184431112 4196091376 :=
  .leaf slice bounds.1

end Direct300.S0360
