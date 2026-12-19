import Direct300.Schedule

namespace Direct300.S0902

def slice : Slice := ⟨3446747838, 3450379730, 10490147105, 10501779074, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226994 := by decide +kernel

def plan : Schedule 3446747838 3450379730 10490147105 10501779074 :=
  .leaf slice bounds.1

end Direct300.S0902
