import Direct300.Schedule

namespace Direct300.S6751

def slice : Slice := ⟨23469775482, 23473094774, 78595476772, 78607120721, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207456 := by decide +kernel

def plan : Schedule 23469775482 23473094774 78595476772 78607120721 :=
  .leaf slice bounds.1

end Direct300.S6751
