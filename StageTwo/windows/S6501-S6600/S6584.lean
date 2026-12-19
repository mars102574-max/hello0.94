import Direct300.Schedule

namespace Direct300.S6584

def slice : Slice := ⟨22915152228, 22918475125, 76650937222, 76662581171, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207682 := by decide +kernel

def plan : Schedule 22915152228 22918475125 76650937222 76662581171 :=
  .leaf slice bounds.1

end Direct300.S6584
