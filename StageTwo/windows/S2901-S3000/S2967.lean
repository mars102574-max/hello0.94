import Direct300.Schedule

namespace Direct300.S2967

def slice : Slice := ⟨10711467468, 10714909545, 34533283948, 34544928959, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215130 := by decide +kernel

def plan : Schedule 10711467468 10714909545 34533283948 34544928959 :=
  .leaf slice bounds.1

end Direct300.S2967
