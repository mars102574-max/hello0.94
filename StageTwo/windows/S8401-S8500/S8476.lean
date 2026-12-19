import Direct300.Schedule

namespace Direct300.S8476

def slice : Slice := ⟨29166474203, 29169761091, 98681289497, 98692933446, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205431 := by decide +kernel

def plan : Schedule 29166474203 29169761091 98681289497 98692933446 :=
  .leaf slice bounds.1

end Direct300.S8476
