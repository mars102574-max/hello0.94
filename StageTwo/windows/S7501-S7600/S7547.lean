import Direct300.Schedule

namespace Direct300.S7547

def slice : Slice := ⟨26105464081, 26108767423, 87864060500, 87875704449, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206459 := by decide +kernel

def plan : Schedule 26105464081 26108767423 87864060500 87875704449 :=
  .leaf slice bounds.1

end Direct300.S7547
