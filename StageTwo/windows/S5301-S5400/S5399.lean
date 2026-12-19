import Direct300.Schedule

namespace Direct300.S5399

def slice : Slice := ⟨18961034117, 18964385847, 62852857176, 62864501127, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209484 := by decide +kernel

def plan : Schedule 18961034117 18964385847 62852857176 62864501127 :=
  .leaf slice bounds.1

end Direct300.S5399
