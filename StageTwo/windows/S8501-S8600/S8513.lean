import Direct300.Schedule

namespace Direct300.S8513

def slice : Slice := ⟨29288078011, 29291364285, 99112115627, 99123759575, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205393 := by decide +kernel

def plan : Schedule 29288078011 29291364285 99112115627 99123759575 :=
  .leaf slice bounds.1

end Direct300.S8513
