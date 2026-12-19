import Direct300.Schedule

namespace Direct300.S9204

def slice : Slice := ⟨31555056205, 31558331511, 107158084665, 107169728613, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204707 := by decide +kernel

def plan : Schedule 31555056205 31558331511 107158084665 107169728613 :=
  .leaf slice bounds.1

end Direct300.S9204
