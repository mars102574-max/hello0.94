import Direct300.Schedule

namespace Direct300.S4413

def slice : Slice := ⟨15642055137, 15645436673, 51371923063, 51383567012, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211346 := by decide +kernel

def plan : Schedule 15642055137 15645436673 51371923063 51383567012 :=
  .leaf slice bounds.1

end Direct300.S4413
