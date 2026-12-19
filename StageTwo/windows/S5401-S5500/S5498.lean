import Direct300.Schedule

namespace Direct300.S5498

def slice : Slice := ⟨19292724532, 19296073601, 64005608167, 64017252116, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209317 := by decide +kernel

def plan : Schedule 19292724532 19296073601 64005608167 64017252116 :=
  .leaf slice bounds.1

end Direct300.S5498
