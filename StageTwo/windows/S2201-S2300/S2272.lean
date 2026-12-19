import Direct300.Schedule

namespace Direct300.S2272

def slice : Slice := ⟨8305417920, 8308901683, 26440002395, 26451647406, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217736 := by decide +kernel

def plan : Schedule 8305417920 8308901683 26440002395 26451647406 :=
  .leaf slice bounds.1

end Direct300.S2272
