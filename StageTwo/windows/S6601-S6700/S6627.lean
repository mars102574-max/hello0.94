import Direct300.Schedule

namespace Direct300.S6627

def slice : Slice := ⟨23058017096, 23061339055, 77151627047, 77163270995, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207623 := by decide +kernel

def plan : Schedule 23058017096 23061339055 77151627047 77163270995 :=
  .leaf slice bounds.1

end Direct300.S6627
