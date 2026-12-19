import Direct300.Schedule

namespace Direct300.S4885

def slice : Slice := ⟨17234522519, 17237888972, 56867867180, 56879511131, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210404 := by decide +kernel

def plan : Schedule 17234522519 17237888972 56867867180 56879511131 :=
  .leaf slice bounds.1

end Direct300.S4885
