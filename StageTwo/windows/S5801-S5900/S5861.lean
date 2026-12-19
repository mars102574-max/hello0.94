import Direct300.Schedule

namespace Direct300.S5861

def slice : Slice := ⟨20506728445, 20510068186, 68232361800, 68244005753, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208734 := by decide +kernel

def plan : Schedule 20506728445 20510068186 68232361800 68244005753 :=
  .leaf slice bounds.1

end Direct300.S5861
