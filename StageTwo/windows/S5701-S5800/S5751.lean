import Direct300.Schedule

namespace Direct300.S5751

def slice : Slice := ⟨20139204423, 20142546922, 66951527366, 66963171315, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208907 := by decide +kernel

def plan : Schedule 20139204423 20142546922 66951527366 66963171315 :=
  .leaf slice bounds.1

end Direct300.S5751
