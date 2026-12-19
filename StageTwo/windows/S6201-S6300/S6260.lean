import Direct300.Schedule

namespace Direct300.S6260

def slice : Slice := ⟨21837360271, 21840690455, 72878297613, 72889941564, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208137 := by decide +kernel

def plan : Schedule 21837360271 21840690455 72878297613 72889941564 :=
  .leaf slice bounds.1

end Direct300.S6260
