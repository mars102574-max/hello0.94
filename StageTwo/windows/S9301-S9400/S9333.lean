import Direct300.Schedule

namespace Direct300.S9333

def slice : Slice := ⟨31977445719, 31980719077, 108660154139, 108671798088, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204585 := by decide +kernel

def plan : Schedule 31977445719 31980719077 108660154139 108671798088 :=
  .leaf slice bounds.1

end Direct300.S9333
