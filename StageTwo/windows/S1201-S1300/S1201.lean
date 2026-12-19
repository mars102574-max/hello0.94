import Direct300.Schedule

namespace Direct300.S1201

def slice : Slice := ⟨4525116122, 4528703580, 13968197300, 13979842306, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 224217 := by decide +kernel

def plan : Schedule 4525116122 4528703580 13968197300 13979842306 :=
  .leaf slice bounds.1

end Direct300.S1201
