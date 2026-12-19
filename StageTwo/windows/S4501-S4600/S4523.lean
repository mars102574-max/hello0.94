import Direct300.Schedule

namespace Direct300.S4523

def slice : Slice := ⟨16013823379, 16017201248, 52652757498, 52664401445, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211117 := by decide +kernel

def plan : Schedule 16013823379 16017201248 52652757498 52664401445 :=
  .leaf slice bounds.1

end Direct300.S4523
