import Direct300.Schedule

namespace Direct300.S7752

def slice : Slice := ⟨26782258436, 26785557965, 90251070128, 90262714077, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206221 := by decide +kernel

def plan : Schedule 26782258436 26785557965 90251070128 90262714077 :=
  .leaf slice bounds.1

end Direct300.S7752
