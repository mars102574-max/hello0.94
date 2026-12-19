import Direct300.Schedule

namespace Direct300.S1131

def slice : Slice := ⟨4273893799, 4277487300, 13153868147, 13165500117, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224594 := by decide +kernel

def plan : Schedule 4273893799 4277487300 13153868147 13165500117 :=
  .leaf slice bounds.1

end Direct300.S1131
