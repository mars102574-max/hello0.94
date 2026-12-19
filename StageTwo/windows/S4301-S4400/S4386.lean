import Direct300.Schedule

namespace Direct300.S4386

def slice : Slice := ⟨15550740859, 15554123310, 51057536428, 51069180377, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211404 := by decide +kernel

def plan : Schedule 15550740859 15554123310 51057536428 51069180377 :=
  .leaf slice bounds.1

end Direct300.S4386
