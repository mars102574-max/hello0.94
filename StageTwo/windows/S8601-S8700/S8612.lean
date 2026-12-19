import Direct300.Schedule

namespace Direct300.S8612

def slice : Slice := ⟨29613339149, 29616623794, 100264866617, 100276510568, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205291 := by decide +kernel

def plan : Schedule 29613339149 29616623794 100264866617 100276510568 :=
  .leaf slice bounds.1

end Direct300.S8612
