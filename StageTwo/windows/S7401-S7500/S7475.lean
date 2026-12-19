import Direct300.Schedule

namespace Direct300.S7475

def slice : Slice := ⟨25867573670, 25870878378, 87025696143, 87037340092, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206545 := by decide +kernel

def plan : Schedule 25867573670 25870878378 87025696143 87037340092 :=
  .leaf slice bounds.1

end Direct300.S7475
