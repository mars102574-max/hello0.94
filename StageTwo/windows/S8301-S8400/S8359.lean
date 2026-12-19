import Direct300.Schedule

namespace Direct300.S8359

def slice : Slice := ⟨28781792804, 28785081654, 97318947416, 97330591365, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205554 := by decide +kernel

def plan : Schedule 28781792804 28785081654 97318947416 97330591365 :=
  .leaf slice bounds.1

end Direct300.S8359
