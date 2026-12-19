import Direct300.Schedule

namespace Direct300.S7425

def slice : Slice := ⟨25702313891, 25705619556, 86443498672, 86455142622, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206605 := by decide +kernel

def plan : Schedule 25702313891 25705619556 86443498672 86455142622 :=
  .leaf slice bounds.1

end Direct300.S7425
