import Direct300.Schedule

namespace Direct300.S0195

def slice : Slice := ⟨803925252, 807849476, 2260487176, 2272147440, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 245264 := by decide +kernel

def plan : Schedule 803925252 807849476 2260487176 2272147440 :=
  .leaf slice bounds.1

end Direct300.S0195
