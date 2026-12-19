import Direct300.Schedule

namespace Direct300.S8871

def slice : Slice := ⟨30463521525, 30466802001, 103280649514, 103292293462, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205030 := by decide +kernel

def plan : Schedule 30463521525 30466802001 103280649514 103292293462 :=
  .leaf slice bounds.1

end Direct300.S8871
