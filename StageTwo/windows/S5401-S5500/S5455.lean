import Direct300.Schedule

namespace Direct300.S5455

def slice : Slice := ⟨19148689324, 19152039542, 63504918344, 63516562293, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209389 := by decide +kernel

def plan : Schedule 19148689324 19152039542 63504918344 63516562293 :=
  .leaf slice bounds.1

end Direct300.S5455
