import Direct300.Schedule

namespace Direct300.S7358

def slice : Slice := ⟨25480790430, 25484097388, 85663354061, 85674998010, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206685 := by decide +kernel

def plan : Schedule 25480790430 25484097388 85663354061 85674998010 :=
  .leaf slice bounds.1

end Direct300.S7358
