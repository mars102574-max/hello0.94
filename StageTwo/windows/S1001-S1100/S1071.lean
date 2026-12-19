import Direct300.Schedule

namespace Direct300.S1071

def slice : Slice := ⟨4058006566, 4061609244, 12455949969, 12467581938, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225168 := by decide +kernel

def plan : Schedule 4058006566 4061609244 12455949969 12467581938 :=
  .leaf slice bounds.1

end Direct300.S1071
