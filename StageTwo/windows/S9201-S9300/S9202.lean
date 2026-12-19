import Direct300.Schedule

namespace Direct300.S9202

def slice : Slice := ⟨31548505546, 31551780883, 107134796765, 107146440714, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204709 := by decide +kernel

def plan : Schedule 31548505546 31551780883 107134796765 107146440714 :=
  .leaf slice bounds.1

end Direct300.S9202
