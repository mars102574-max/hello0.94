import Direct300.Schedule

namespace Direct300.S6429

def slice : Slice := ⟨22399836293, 22403162626, 74846125064, 74857769012, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207896 := by decide +kernel

def plan : Schedule 22399836293 22403162626 74846125064 74857769012 :=
  .leaf slice bounds.1

end Direct300.S6429
