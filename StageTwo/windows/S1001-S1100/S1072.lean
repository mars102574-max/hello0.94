import Direct300.Schedule

namespace Direct300.S1072

def slice : Slice := ⟨4061609244, 4065211765, 12467581938, 12479213909, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225158 := by decide +kernel

def plan : Schedule 4061609244 4065211765 12467581938 12479213909 :=
  .leaf slice bounds.1

end Direct300.S1072
