import Direct300.Schedule

namespace Direct300.S2435

def slice : Slice := ⟨8872375824, 8875848670, 28338138932, 28349783941, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217053 := by decide +kernel

def plan : Schedule 8872375824 8875848670 28338138932 28349783941 :=
  .leaf slice bounds.1

end Direct300.S2435
