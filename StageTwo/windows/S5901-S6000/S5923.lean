import Direct300.Schedule

namespace Direct300.S5923

def slice : Slice := ⟨20713745560, 20717083769, 68954286665, 68965930612, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208639 := by decide +kernel

def plan : Schedule 20713745560 20717083769 68954286665 68965930612 :=
  .leaf slice bounds.1

end Direct300.S5923
