import Direct300.Schedule

namespace Direct300.S0102

def slice : Slice := ⟨433369332, 437530260, 1175933921, 1187889870, 11955949⟩

theorem bounds : slice.Valid ∧ slice.pages = 260058 := by decide +kernel

def plan : Schedule 433369332 437530260 1175933921 1187889870 :=
  .leaf slice bounds.1

end Direct300.S0102
