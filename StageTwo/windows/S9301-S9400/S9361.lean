import Direct300.Schedule

namespace Direct300.S9361

def slice : Slice := ⟨32069094082, 32072367021, 108986184723, 108997828672, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204559 := by decide +kernel

def plan : Schedule 32069094082 32072367021 108986184723 108997828672 :=
  .leaf slice bounds.1

end Direct300.S9361
