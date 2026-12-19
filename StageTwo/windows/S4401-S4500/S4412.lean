import Direct300.Schedule

namespace Direct300.S4412

def slice : Slice := ⟨15638673567, 15642055137, 51360279114, 51371923063, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211349 := by decide +kernel

def plan : Schedule 15638673567 15642055137 51360279114 51371923063 :=
  .leaf slice bounds.1

end Direct300.S4412
