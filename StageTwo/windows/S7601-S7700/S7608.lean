import Direct300.Schedule

namespace Direct300.S7608

def slice : Slice := ⟨26306933522, 26310235718, 88574341416, 88585985364, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206388 := by decide +kernel

def plan : Schedule 26306933522 26310235718 88574341416 88585985364 :=
  .leaf slice bounds.1

end Direct300.S7608
