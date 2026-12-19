import Direct300.Schedule

namespace Direct300.S2305

def slice : Slice := ⟨8420345555, 8423827040, 26824287707, 26835932716, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217593 := by decide +kernel

def plan : Schedule 8420345555 8423827040 26824287707 26835932716 :=
  .leaf slice bounds.1

end Direct300.S2305
