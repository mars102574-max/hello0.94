import Direct300.Schedule

namespace Direct300.S5398

def slice : Slice := ⟨18957682361, 18961034117, 62841213228, 62852857176, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209485 := by decide +kernel

def plan : Schedule 18957682361 18961034117 62841213228 62852857176 :=
  .leaf slice bounds.1

end Direct300.S5398
