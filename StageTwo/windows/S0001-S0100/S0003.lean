import Direct300.Schedule

namespace Direct300.S0003

def slice : Slice := ⟨10970484, 16000000, 23349073, 35014654, 11665581⟩

theorem bounds : slice.Valid ∧ slice.pages = 314345 := by decide +kernel

def plan : Schedule 10970484 16000000 23349073 35014654 :=
  .leaf slice bounds.1

end Direct300.S0003
