import Direct300.Schedule

namespace Direct300.S1509

def slice : Slice := ⟨5624005945, 5627555581, 17554860202, 17566505213, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221853 := by decide +kernel

def plan : Schedule 5624005945 5627555581 17554860202 17566505213 :=
  .leaf slice bounds.1

end Direct300.S1509
