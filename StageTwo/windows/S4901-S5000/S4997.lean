import Direct300.Schedule

namespace Direct300.S4997

def slice : Slice := ⟨17611378652, 17614741757, 58171989515, 58183633464, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210195 := by decide +kernel

def plan : Schedule 17611378652 17614741757 58171989515 58183633464 :=
  .leaf slice bounds.1

end Direct300.S4997
