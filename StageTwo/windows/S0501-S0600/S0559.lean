import Direct300.Schedule

namespace Direct300.S0559

def slice : Slice := ⟨2187831890, 2191547649, 6500381524, 6512013493, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232235 := by decide +kernel

def plan : Schedule 2187831890 2191547649 6500381524 6512013493 :=
  .leaf slice bounds.1

end Direct300.S0559
