import Direct300.Schedule

namespace Direct300.S0563

def slice : Slice := ⟨2202693008, 2206407490, 6546909403, 6558541372, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232156 := by decide +kernel

def plan : Schedule 2202693008 2206407490 6546909403 6558541372 :=
  .leaf slice bounds.1

end Direct300.S0563
