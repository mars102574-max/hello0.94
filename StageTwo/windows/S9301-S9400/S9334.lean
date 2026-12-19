import Direct300.Schedule

namespace Direct300.S9334

def slice : Slice := ⟨31980719077, 31983992420, 108671798088, 108683442037, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204584 := by decide +kernel

def plan : Schedule 31980719077 31983992420 108671798088 108683442037 :=
  .leaf slice bounds.1

end Direct300.S9334
