import Direct300.Schedule

namespace Direct300.S6153

def slice : Slice := ⟨21480896243, 21484228923, 71632395027, 71644038976, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208293 := by decide +kernel

def plan : Schedule 21480896243 21484228923 71632395027 71644038976 :=
  .leaf slice bounds.1

end Direct300.S6153
