import Direct300.Schedule

namespace Direct300.S6074

def slice : Slice := ⟨21217539752, 21220874306, 70712523025, 70724166976, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208410 := by decide +kernel

def plan : Schedule 21217539752 21220874306 70712523025 70724166976 :=
  .leaf slice bounds.1

end Direct300.S6074
