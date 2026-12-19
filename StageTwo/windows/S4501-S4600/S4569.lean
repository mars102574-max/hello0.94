import Direct300.Schedule

namespace Direct300.S4569

def slice : Slice := ⟨16169171448, 16172547812, 53188379169, 53200023116, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211023 := by decide +kernel

def plan : Schedule 16169171448 16172547812 53188379169 53200023116 :=
  .leaf slice bounds.1

end Direct300.S4569
