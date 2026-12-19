import Direct300.Schedule

namespace Direct300.S6158

def slice : Slice := ⟨21497559408, 21500891970, 71690614776, 71702258725, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208286 := by decide +kernel

def plan : Schedule 21497559408 21500891970 71690614776 71702258725 :=
  .leaf slice bounds.1

end Direct300.S6158
