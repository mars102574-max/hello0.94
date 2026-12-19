import Direct300.Schedule

namespace Direct300.S8655

def slice : Slice := ⟨29754564133, 29757848076, 100765556442, 100777200390, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205247 := by decide +kernel

def plan : Schedule 29754564133 29757848076 100765556442 100777200390 :=
  .leaf slice bounds.1

end Direct300.S8655
