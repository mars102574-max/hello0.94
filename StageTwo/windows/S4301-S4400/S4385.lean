import Direct300.Schedule

namespace Direct300.S4385

def slice : Slice := ⟨15547358373, 15550740859, 51045892477, 51057536428, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211406 := by decide +kernel

def plan : Schedule 15547358373 15550740859 51045892477 51057536428 :=
  .leaf slice bounds.1

end Direct300.S4385
