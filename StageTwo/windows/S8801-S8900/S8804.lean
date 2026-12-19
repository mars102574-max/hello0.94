import Direct300.Schedule

namespace Direct300.S8804

def slice : Slice := ⟨30243693434, 30246974976, 102500504904, 102512148853, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205097 := by decide +kernel

def plan : Schedule 30243693434 30246974976 102500504904 102512148853 :=
  .leaf slice bounds.1

end Direct300.S8804
