import Direct300.Schedule

namespace Direct300.S0595

def slice : Slice := ⟨2321401787, 2325106394, 6919132432, 6930764400, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 231538 := by decide +kernel

def plan : Schedule 2321401787 2325106394 6919132432 6930764400 :=
  .leaf slice bounds.1

end Direct300.S0595
