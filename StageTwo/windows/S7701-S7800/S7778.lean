import Direct300.Schedule

namespace Direct300.S7778

def slice : Slice := ⟨26868040249, 26871339302, 90553812814, 90565456761, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206191 := by decide +kernel

def plan : Schedule 26868040249 26871339302 90553812814 90565456761 :=
  .leaf slice bounds.1

end Direct300.S7778
