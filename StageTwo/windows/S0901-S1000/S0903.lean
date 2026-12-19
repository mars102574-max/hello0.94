import Direct300.Schedule

namespace Direct300.S0903

def slice : Slice := ⟨3450379730, 3454011432, 10501779074, 10513411044, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226982 := by decide +kernel

def plan : Schedule 3450379730 3454011432 10501779074 10513411044 :=
  .leaf slice bounds.1

end Direct300.S0903
