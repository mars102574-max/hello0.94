import Direct300.Schedule

namespace Direct300.S6586

def slice : Slice := ⟨22921798001, 22925120854, 76674225121, 76685869068, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207679 := by decide +kernel

def plan : Schedule 22921798001 22925120854 76674225121 76685869068 :=
  .leaf slice bounds.1

end Direct300.S6586
