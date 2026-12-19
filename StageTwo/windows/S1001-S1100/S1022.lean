import Direct300.Schedule

namespace Direct300.S1022

def slice : Slice := ⟨3881278953, 3884889553, 11885983456, 11897615428, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 225663 := by decide +kernel

def plan : Schedule 3881278953 3884889553 11885983456 11897615428 :=
  .leaf slice bounds.1

end Direct300.S1022
