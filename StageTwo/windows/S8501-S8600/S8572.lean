import Direct300.Schedule

namespace Direct300.S8572

def slice : Slice := ⟨29481939922, 29485225222, 99799108642, 99810752589, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205332 := by decide +kernel

def plan : Schedule 29481939922 29485225222 99799108642 99810752589 :=
  .leaf slice bounds.1

end Direct300.S8572
