import Direct300.Schedule

namespace Direct300.S0296

def slice : Slice := ⟨1195879175, 1199721832, 3438174068, 3449834335, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 240167 := by decide +kernel

def plan : Schedule 1195879175 1199721832 3438174068 3449834335 :=
  .leaf slice bounds.1

end Direct300.S0296
