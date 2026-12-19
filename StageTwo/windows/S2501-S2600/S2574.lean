import Direct300.Schedule

namespace Direct300.S2574

def slice : Slice := ⟨9354495141, 9357959289, 29956795243, 29968440254, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216510 := by decide +kernel

def plan : Schedule 9354495141 9357959289 29956795243 29968440254 :=
  .leaf slice bounds.1

end Direct300.S2574
