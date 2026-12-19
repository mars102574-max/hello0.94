import Direct300.Schedule

namespace Direct300.S7415

def slice : Slice := ⟨25669256183, 25672562040, 86327059177, 86338703126, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206617 := by decide +kernel

def plan : Schedule 25669256183 25672562040 86327059177 86338703126 :=
  .leaf slice bounds.1

end Direct300.S7415
