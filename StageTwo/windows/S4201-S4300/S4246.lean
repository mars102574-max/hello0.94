import Direct300.Schedule

namespace Direct300.S4246

def slice : Slice := ⟨15076819462, 15080207068, 49427251010, 49438896018, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211726 := by decide +kernel

def plan : Schedule 15076819462 15080207068 49427251010 49438896018 :=
  .leaf slice bounds.1

end Direct300.S4246
