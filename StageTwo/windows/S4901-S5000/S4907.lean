import Direct300.Schedule

namespace Direct300.S4907

def slice : Slice := ⟨17308577493, 17311943281, 57124034068, 57135678017, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210362 := by decide +kernel

def plan : Schedule 17308577493 17311943281 57124034068 57135678017 :=
  .leaf slice bounds.1

end Direct300.S4907
