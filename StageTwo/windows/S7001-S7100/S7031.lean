import Direct300.Schedule

namespace Direct300.S7031

def slice : Slice := ⟨24398357611, 24401671070, 81855782607, 81867426556, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207092 := by decide +kernel

def plan : Schedule 24398357611 24401671070 81855782607 81867426556 :=
  .leaf slice bounds.1

end Direct300.S7031
