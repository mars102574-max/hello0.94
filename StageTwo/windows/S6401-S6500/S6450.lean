import Direct300.Schedule

namespace Direct300.S6450

def slice : Slice := ⟨22469684581, 22473010443, 75090648002, 75102291950, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207867 := by decide +kernel

def plan : Schedule 22469684581 22473010443 75090648002 75102291950 :=
  .leaf slice bounds.1

end Direct300.S6450
