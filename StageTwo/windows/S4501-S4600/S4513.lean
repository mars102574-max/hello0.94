import Direct300.Schedule

namespace Direct300.S4513

def slice : Slice := ⟨15980042874, 15983421073, 52536318000, 52547961951, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211138 := by decide +kernel

def plan : Schedule 15980042874 15983421073 52536318000 52547961951 :=
  .leaf slice bounds.1

end Direct300.S4513
