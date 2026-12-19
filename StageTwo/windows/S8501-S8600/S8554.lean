import Direct300.Schedule

namespace Direct300.S8554

def slice : Slice := ⟨29422801696, 29426087293, 99589517552, 99601161501, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205350 := by decide +kernel

def plan : Schedule 29422801696 29426087293 99589517552 99601161501 :=
  .leaf slice bounds.1

end Direct300.S8554
