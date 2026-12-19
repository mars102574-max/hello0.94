import Direct300.Schedule

namespace Direct300.S1214

def slice : Slice := ⟨4571742250, 4575327907, 14119582420, 14131227430, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 224104 := by decide +kernel

def plan : Schedule 4571742250 4575327907 14119582420 14131227430 :=
  .leaf slice bounds.1

end Direct300.S1214
