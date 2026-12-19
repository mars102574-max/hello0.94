import Direct300.Schedule

namespace Direct300.S6602

def slice : Slice := ⟨22974961034, 22978283538, 76860528311, 76872172261, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207657 := by decide +kernel

def plan : Schedule 22974961034 22978283538 76860528311 76872172261 :=
  .leaf slice bounds.1

end Direct300.S6602
