import Direct300.Schedule

namespace Direct300.S7063

def slice : Slice := ⟨24504378219, 24507691028, 82228388987, 82240032936, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207051 := by decide +kernel

def plan : Schedule 24504378219 24507691028 82228388987 82240032936 :=
  .leaf slice bounds.1

end Direct300.S7063
