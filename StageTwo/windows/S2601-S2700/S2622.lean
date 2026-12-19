import Direct300.Schedule

namespace Direct300.S2622

def slice : Slice := ⟨9520706178, 9524167440, 30515755696, 30527400707, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216329 := by decide +kernel

def plan : Schedule 9520706178 9524167440 30515755696 30527400707 :=
  .leaf slice bounds.1

end Direct300.S2622
