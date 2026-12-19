import Direct300.Schedule

namespace Direct300.S0429

def slice : Slice := ⟨1701787963, 1705551748, 4988225473, 4999857444, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 235237 := by decide +kernel

def plan : Schedule 1701787963 1705551748 4988225473 4999857444 :=
  .leaf slice bounds.1

end Direct300.S0429
