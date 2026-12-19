import Direct300.Schedule

namespace Direct300.S6070

def slice : Slice := ⟨21204201299, 21207535948, 70665947229, 70677591178, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208416 := by decide +kernel

def plan : Schedule 21204201299 21207535948 70665947229 70677591178 :=
  .leaf slice bounds.1

end Direct300.S6070
