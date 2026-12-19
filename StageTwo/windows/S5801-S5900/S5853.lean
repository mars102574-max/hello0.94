import Direct300.Schedule

namespace Direct300.S5853

def slice : Slice := ⟨20480009631, 20483349569, 68139210207, 68150854154, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208747 := by decide +kernel

def plan : Schedule 20480009631 20483349569 68139210207 68150854154 :=
  .leaf slice bounds.1

end Direct300.S5853
