import Direct300.Schedule

namespace Direct300.S4633

def slice : Slice := ⟨16385193519, 16388567817, 53933591930, 53945235879, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210894 := by decide +kernel

def plan : Schedule 16385193519 16388567817 53933591930 53945235879 :=
  .leaf slice bounds.1

end Direct300.S4633
