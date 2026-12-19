import Direct300.Schedule

namespace Direct300.S6596

def slice : Slice := ⟨22955025552, 22958348187, 76790664615, 76802308564, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207665 := by decide +kernel

def plan : Schedule 22955025552 22958348187 76790664615 76802308564 :=
  .leaf slice bounds.1

end Direct300.S6596
