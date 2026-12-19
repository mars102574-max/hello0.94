import Direct300.Schedule

namespace Direct300.S0632

def slice : Slice := ⟨2458277161, 2461971051, 7349515306, 7361147277, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230869 := by decide +kernel

def plan : Schedule 2458277161 2461971051 7349515306 7361147277 :=
  .leaf slice bounds.1

end Direct300.S0632
