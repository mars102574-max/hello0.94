import Direct300.Schedule

namespace Direct300.S7160

def slice : Slice := ⟨24825626725, 24828937581, 83357852079, 83369496026, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206929 := by decide +kernel

def plan : Schedule 24825626725 24828937581 83357852079 83369496026 :=
  .leaf slice bounds.1

end Direct300.S7160
