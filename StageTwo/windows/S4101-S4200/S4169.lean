import Direct300.Schedule

namespace Direct300.S4169

def slice : Slice := ⟨14815867264, 14819257610, 48530585282, 48542230290, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211897 := by decide +kernel

def plan : Schedule 14815867264 14819257610 48530585282 48542230290 :=
  .leaf slice bounds.1

end Direct300.S4169
