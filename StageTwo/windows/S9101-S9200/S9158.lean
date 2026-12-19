import Direct300.Schedule

namespace Direct300.S9158

def slice : Slice := ⟨31404375626, 31407651635, 106622462992, 106634106943, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204751 := by decide +kernel

def plan : Schedule 31404375626 31407651635 106622462992 106634106943 :=
  .leaf slice bounds.1

end Direct300.S9158
