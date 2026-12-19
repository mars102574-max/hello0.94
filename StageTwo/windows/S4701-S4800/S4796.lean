import Direct300.Schedule

namespace Direct300.S4796

def slice : Slice := ⟨16934786280, 16938155452, 55831555686, 55843199635, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210574 := by decide +kernel

def plan : Schedule 16934786280 16938155452 55831555686 55843199635 :=
  .leaf slice bounds.1

end Direct300.S4796
