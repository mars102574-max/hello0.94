import Direct300.Schedule

namespace Direct300.S1918

def slice : Slice := ⟨7067524989, 7071035724, 22317669059, 22329314066, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219421 := by decide +kernel

def plan : Schedule 7067524989 7071035724 22317669059 22329314066 :=
  .leaf slice bounds.1

end Direct300.S1918
