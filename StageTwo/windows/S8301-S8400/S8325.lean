import Direct300.Schedule

namespace Direct300.S8325

def slice : Slice := ⟨28669961834, 28673251260, 96923053137, 96934697086, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205590 := by decide +kernel

def plan : Schedule 28669961834 28673251260 96923053137 96934697086 :=
  .leaf slice bounds.1

end Direct300.S8325
