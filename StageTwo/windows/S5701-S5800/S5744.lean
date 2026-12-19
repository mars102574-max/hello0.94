import Direct300.Schedule

namespace Direct300.S5744

def slice : Slice := ⟨20115806218, 20119148895, 66870019720, 66881663670, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208918 := by decide +kernel

def plan : Schedule 20115806218 20119148895 66870019720 66881663670 :=
  .leaf slice bounds.1

end Direct300.S5744
