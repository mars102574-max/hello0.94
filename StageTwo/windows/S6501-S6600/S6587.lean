import Direct300.Schedule

namespace Direct300.S6587

def slice : Slice := ⟨22925120854, 22928443686, 76685869068, 76697513020, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207677 := by decide +kernel

def plan : Schedule 22925120854 22928443686 76685869068 76697513020 :=
  .leaf slice bounds.1

end Direct300.S6587
