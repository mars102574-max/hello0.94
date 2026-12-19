import Direct300.Schedule

namespace Direct300.S0593

def slice : Slice := ⟨2313991672, 2317696879, 6895868492, 6907500460, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 231576 := by decide +kernel

def plan : Schedule 2313991672 2317696879 6895868492 6907500460 :=
  .leaf slice bounds.1

end Direct300.S0593
