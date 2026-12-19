import Direct300.Schedule

namespace Direct300.S5557

def slice : Slice := ⟨19490274240, 19493621748, 64692601183, 64704245134, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209220 := by decide +kernel

def plan : Schedule 19490274240 19493621748 64692601183 64704245134 :=
  .leaf slice bounds.1

end Direct300.S5557
