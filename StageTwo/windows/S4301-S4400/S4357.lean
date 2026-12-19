import Direct300.Schedule

namespace Direct300.S4357

def slice : Slice := ⟨15452630623, 15456014373, 50719847054, 50731492066, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211485 := by decide +kernel

def plan : Schedule 15452630623 15456014373 50719847054 50731492066 :=
  .leaf slice bounds.1

end Direct300.S4357
