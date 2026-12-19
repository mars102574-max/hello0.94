import Direct300.Schedule

namespace Direct300.S5865

def slice : Slice := ⟨20520087257, 20523426898, 68278937599, 68290581550, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208728 := by decide +kernel

def plan : Schedule 20520087257 20523426898 68278937599 68290581550 :=
  .leaf slice bounds.1

end Direct300.S5865
