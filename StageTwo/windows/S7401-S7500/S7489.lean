import Direct300.Schedule

namespace Direct300.S7489

def slice : Slice := ⟨25913837849, 25917142291, 87188711434, 87200355385, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206528 := by decide +kernel

def plan : Schedule 25913837849 25917142291 87188711434 87200355385 :=
  .leaf slice bounds.1

end Direct300.S7489
