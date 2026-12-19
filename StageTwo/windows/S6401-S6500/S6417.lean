import Direct300.Schedule

namespace Direct300.S6417

def slice : Slice := ⟨22359918541, 22363245144, 74706397670, 74718041619, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207913 := by decide +kernel

def plan : Schedule 22359918541 22363245144 74706397670 74718041619 :=
  .leaf slice bounds.1

end Direct300.S6417
