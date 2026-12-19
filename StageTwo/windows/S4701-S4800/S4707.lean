import Direct300.Schedule

namespace Direct300.S4707

def slice : Slice := ⟨16634805514, 16638177461, 54795244186, 54806888135, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210747 := by decide +kernel

def plan : Schedule 16634805514 16638177461 54795244186 54806888135 :=
  .leaf slice bounds.1

end Direct300.S4707
