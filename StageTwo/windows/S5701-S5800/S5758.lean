import Direct300.Schedule

namespace Direct300.S5758

def slice : Slice := ⟨20162601386, 20165943708, 67033035014, 67044678963, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208896 := by decide +kernel

def plan : Schedule 20162601386 20165943708 67033035014 67044678963 :=
  .leaf slice bounds.1

end Direct300.S5758
