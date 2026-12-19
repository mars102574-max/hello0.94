import Direct300.Schedule

namespace Direct300.S0295

def slice : Slice := ⟨1192035871, 1195879175, 3426513803, 3438174068, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 240207 := by decide +kernel

def plan : Schedule 1192035871 1195879175 3426513803 3438174068 :=
  .leaf slice bounds.1

end Direct300.S0295
