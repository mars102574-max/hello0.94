import Direct300.Schedule

namespace Direct300.S2280

def slice : Slice := ⟨8333286078, 8336769285, 26533162473, 26544807480, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217701 := by decide +kernel

def plan : Schedule 8333286078 8336769285 26533162473 26544807480 :=
  .leaf slice bounds.1

end Direct300.S2280
