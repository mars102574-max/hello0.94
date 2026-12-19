import Direct300.Schedule

namespace Direct300.S4390

def slice : Slice := ⟨15564270461, 15567652776, 51104112226, 51115756174, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211395 := by decide +kernel

def plan : Schedule 15564270461 15567652776 51104112226 51115756174 :=
  .leaf slice bounds.1

end Direct300.S4390
