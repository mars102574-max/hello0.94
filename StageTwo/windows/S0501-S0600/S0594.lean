import Direct300.Schedule

namespace Direct300.S0594

def slice : Slice := ⟨2317696879, 2321401787, 6907500460, 6919132432, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 231557 := by decide +kernel

def plan : Schedule 2317696879 2321401787 6907500460 6919132432 :=
  .leaf slice bounds.1

end Direct300.S0594
