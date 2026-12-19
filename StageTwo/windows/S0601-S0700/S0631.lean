import Direct300.Schedule

namespace Direct300.S0631

def slice : Slice := ⟨2454582991, 2458277161, 7337883337, 7349515306, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230886 := by decide +kernel

def plan : Schedule 2454582991 2458277161 7337883337 7349515306 :=
  .leaf slice bounds.1

end Direct300.S0631
