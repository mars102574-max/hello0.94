import Direct300.Schedule

namespace Direct300.S5752

def slice : Slice := ⟨20142546922, 20145889396, 66963171315, 66974815265, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208905 := by decide +kernel

def plan : Schedule 20142546922 20145889396 66963171315 66974815265 :=
  .leaf slice bounds.1

end Direct300.S5752
