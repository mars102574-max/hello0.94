import Direct300.Schedule

namespace Direct300.S1637

def slice : Slice := ⟨6077502183, 6081038518, 19045421412, 19057066418, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 221021 := by decide +kernel

def plan : Schedule 6077502183 6081038518 19045421412 19057066418 :=
  .leaf slice bounds.1

end Direct300.S1637
