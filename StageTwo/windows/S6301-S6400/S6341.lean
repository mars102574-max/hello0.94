import Direct300.Schedule

namespace Direct300.S6341

def slice : Slice := ⟨22107030588, 22110358912, 73821457516, 73833101465, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208021 := by decide +kernel

def plan : Schedule 22107030588 22110358912 73821457516 73833101465 :=
  .leaf slice bounds.1

end Direct300.S6341
