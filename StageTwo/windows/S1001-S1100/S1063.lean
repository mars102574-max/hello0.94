import Direct300.Schedule

namespace Direct300.S1063

def slice : Slice := ⟨4029179450, 4032783394, 12362894212, 12374526181, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225247 := by decide +kernel

def plan : Schedule 4029179450 4032783394 12362894212 12374526181 :=
  .leaf slice bounds.1

end Direct300.S1063
