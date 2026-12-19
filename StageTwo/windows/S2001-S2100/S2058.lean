import Direct300.Schedule

namespace Direct300.S2058

def slice : Slice := ⟨7558234674, 7561734141, 23947970378, 23959615389, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218717 := by decide +kernel

def plan : Schedule 7558234674 7561734141 23947970378 23959615389 :=
  .leaf slice bounds.1

end Direct300.S2058
