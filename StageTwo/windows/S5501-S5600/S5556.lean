import Direct300.Schedule

namespace Direct300.S5556

def slice : Slice := ⟨19486926705, 19490274240, 64680957231, 64692601183, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209221 := by decide +kernel

def plan : Schedule 19486926705 19490274240 64680957231 64692601183 :=
  .leaf slice bounds.1

end Direct300.S5556
