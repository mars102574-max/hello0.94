import Direct300.Schedule

namespace Direct300.S7328

def slice : Slice := ⟨25381572645, 25384880187, 85314035580, 85325679530, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206722 := by decide +kernel

def plan : Schedule 25381572645 25384880187 85314035580 85325679530 :=
  .leaf slice bounds.1

end Direct300.S7328
