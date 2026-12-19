import Direct300.Schedule

namespace Direct300.S4454

def slice : Slice := ⟨15780670510, 15784050668, 51849324986, 51860968936, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211260 := by decide +kernel

def plan : Schedule 15780670510 15784050668 51849324986 51860968936 :=
  .leaf slice bounds.1

end Direct300.S4454
