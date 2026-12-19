import Direct300.Schedule

namespace Direct300.S4306

def slice : Slice := ⟨15280013776, 15283399284, 50125951575, 50137596584, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211595 := by decide +kernel

def plan : Schedule 15280013776 15283399284 50125951575 50137596584 :=
  .leaf slice bounds.1

end Direct300.S4306
