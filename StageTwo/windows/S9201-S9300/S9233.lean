import Direct300.Schedule

namespace Direct300.S9233

def slice : Slice := ⟨31650033920, 31653308786, 107495759198, 107507403147, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204680 := by decide +kernel

def plan : Schedule 31650033920 31653308786 107495759198 107507403147 :=
  .leaf slice bounds.1

end Direct300.S9233
