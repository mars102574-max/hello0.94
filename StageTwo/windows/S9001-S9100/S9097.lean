import Direct300.Schedule

namespace Direct300.S9097

def slice : Slice := ⟨31204510106, 31207787051, 105912182078, 105923826027, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204810 := by decide +kernel

def plan : Schedule 31204510106 31207787051 105912182078 105923826027 :=
  .leaf slice bounds.1

end Direct300.S9097
