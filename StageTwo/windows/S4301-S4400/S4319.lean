import Direct300.Schedule

namespace Direct300.S4319

def slice : Slice := ⟨15324022676, 15327407733, 50277336697, 50288981704, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211567 := by decide +kernel

def plan : Schedule 15324022676 15327407733 50277336697 50288981704 :=
  .leaf slice bounds.1

end Direct300.S4319
