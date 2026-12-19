import Direct300.Schedule

namespace Direct300.S8573

def slice : Slice := ⟨29485225222, 29488510507, 99810752589, 99822396540, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205331 := by decide +kernel

def plan : Schedule 29485225222 29488510507 99810752589 99822396540 :=
  .leaf slice bounds.1

end Direct300.S8573
