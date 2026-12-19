import Direct300.Schedule

namespace Direct300.S6421

def slice : Slice := ⟨22373224818, 22376551331, 74752973468, 74764617417, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207908 := by decide +kernel

def plan : Schedule 22373224818 22376551331 74752973468 74764617417 :=
  .leaf slice bounds.1

end Direct300.S6421
