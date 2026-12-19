import Direct300.Schedule

namespace Direct300.S0087

def slice : Slice := ⟨371907561, 375927820, 1000106403, 1011560676, 11454273⟩

theorem bounds : slice.Valid ∧ slice.pages = 251267 := by decide +kernel

def plan : Schedule 371907561 375927820 1000106403 1011560676 :=
  .leaf slice bounds.1

end Direct300.S0087
