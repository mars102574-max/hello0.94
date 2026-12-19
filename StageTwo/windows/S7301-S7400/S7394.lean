import Direct300.Schedule

namespace Direct300.S7394

def slice : Slice := ⟨25599828732, 25603134994, 86082536240, 86094180191, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206642 := by decide +kernel

def plan : Schedule 25599828732 25603134994 86082536240 86094180191 :=
  .leaf slice bounds.1

end Direct300.S7394
