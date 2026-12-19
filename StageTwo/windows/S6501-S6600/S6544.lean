import Direct300.Schedule

namespace Direct300.S6544

def slice : Slice := ⟨22782218353, 22785542128, 76185179245, 76196823193, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207736 := by decide +kernel

def plan : Schedule 22782218353 22785542128 76185179245 76196823193 :=
  .leaf slice bounds.1

end Direct300.S6544
