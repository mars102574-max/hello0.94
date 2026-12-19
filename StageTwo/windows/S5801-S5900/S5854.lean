import Direct300.Schedule

namespace Direct300.S5854

def slice : Slice := ⟨20483349569, 20486689483, 68150854154, 68162498103, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208745 := by decide +kernel

def plan : Schedule 20483349569 20486689483 68150854154 68162498103 :=
  .leaf slice bounds.1

end Direct300.S5854
