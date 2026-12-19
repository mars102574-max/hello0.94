import Direct300.Schedule

namespace Direct300.S6335

def slice : Slice := ⟨22087060164, 22090388625, 73751593820, 73763237769, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208029 := by decide +kernel

def plan : Schedule 22087060164 22090388625 73751593820 73763237769 :=
  .leaf slice bounds.1

end Direct300.S6335
