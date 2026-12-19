import Direct300.Schedule

namespace Direct300.S4311

def slice : Slice := ⟨15296940969, 15300326304, 50184176622, 50195821632, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211584 := by decide +kernel

def plan : Schedule 15296940969 15300326304 50184176622 50195821632 :=
  .leaf slice bounds.1

end Direct300.S4311
