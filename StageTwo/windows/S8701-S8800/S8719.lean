import Direct300.Schedule

namespace Direct300.S8719

def slice : Slice := ⟨29964703802, 29967986708, 101510769204, 101522413153, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205182 := by decide +kernel

def plan : Schedule 29964703802 29967986708 101510769204 101522413153 :=
  .leaf slice bounds.1

end Direct300.S8719
