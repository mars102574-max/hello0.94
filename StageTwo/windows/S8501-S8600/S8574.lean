import Direct300.Schedule

namespace Direct300.S8574

def slice : Slice := ⟨29488510507, 29491795774, 99822396540, 99834040487, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205330 := by decide +kernel

def plan : Schedule 29488510507 29491795774 99822396540 99834040487 :=
  .leaf slice bounds.1

end Direct300.S8574
