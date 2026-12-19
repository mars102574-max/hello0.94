import Direct300.Schedule

namespace Direct300.S5515

def slice : Slice := ⟨19349655088, 19353003705, 64203555306, 64215199255, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209289 := by decide +kernel

def plan : Schedule 19349655088 19353003705 64203555306 64215199255 :=
  .leaf slice bounds.1

end Direct300.S5515
