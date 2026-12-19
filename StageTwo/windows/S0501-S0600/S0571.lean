import Direct300.Schedule

namespace Direct300.S0571

def slice : Slice := ⟨2232400000, 2236111957, 6639965159, 6651597129, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231998 := by decide +kernel

def plan : Schedule 2232400000 2236111957 6639965159 6651597129 :=
  .leaf slice bounds.1

end Direct300.S0571
