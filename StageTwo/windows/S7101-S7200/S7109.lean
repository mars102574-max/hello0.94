import Direct300.Schedule

namespace Direct300.S7109

def slice : Slice := ⟨24656746487, 24660058367, 82764010659, 82775654611, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206993 := by decide +kernel

def plan : Schedule 24656746487 24660058367 82764010659 82775654611 :=
  .leaf slice bounds.1

end Direct300.S7109
