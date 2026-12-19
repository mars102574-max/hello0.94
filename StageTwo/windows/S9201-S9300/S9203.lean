import Direct300.Schedule

namespace Direct300.S9203

def slice : Slice := ⟨31551780883, 31555056205, 107146440714, 107158084665, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204708 := by decide +kernel

def plan : Schedule 31551780883 31555056205 107146440714 107158084665 :=
  .leaf slice bounds.1

end Direct300.S9203
