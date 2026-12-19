import Direct300.Schedule

namespace Direct300.S5852

def slice : Slice := ⟨20476669667, 20480009631, 68127566258, 68139210207, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208748 := by decide +kernel

def plan : Schedule 20476669667 20480009631 68127566258 68139210207 :=
  .leaf slice bounds.1

end Direct300.S5852
