import Direct300.Schedule

namespace Direct300.S5542

def slice : Slice := ⟨19440058461, 19443406364, 64517941941, 64529585890, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209244 := by decide +kernel

def plan : Schedule 19440058461 19443406364 64517941941 64529585890 :=
  .leaf slice bounds.1

end Direct300.S5542
