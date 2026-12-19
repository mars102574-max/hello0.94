import Direct300.Schedule

namespace Direct300.S4445

def slice : Slice := ⟨15750247582, 15753628041, 51744529443, 51756173392, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211279 := by decide +kernel

def plan : Schedule 15750247582 15753628041 51744529443 51756173392 :=
  .leaf slice bounds.1

end Direct300.S4445
