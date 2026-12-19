import Direct300.Schedule

namespace Direct300.S8575

def slice : Slice := ⟨29491795774, 29495081026, 99834040487, 99845684439, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205329 := by decide +kernel

def plan : Schedule 29491795774 29495081026 99834040487 99845684439 :=
  .leaf slice bounds.1

end Direct300.S8575
