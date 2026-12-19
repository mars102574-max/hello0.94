import Direct300.Schedule

namespace Direct300.S5608

def slice : Slice := ⟨19660963715, 19664309888, 65286442602, 65298086551, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209136 := by decide +kernel

def plan : Schedule 19660963715 19664309888 65286442602 65298086551 :=
  .leaf slice bounds.1

end Direct300.S5608
