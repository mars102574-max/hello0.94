import Direct300.Schedule

namespace Direct300.S5376

def slice : Slice := ⟨18883936837, 18887289192, 62585046340, 62596690288, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209523 := by decide +kernel

def plan : Schedule 18883936837 18887289192 62585046340 62596690288 :=
  .leaf slice bounds.1

end Direct300.S5376
