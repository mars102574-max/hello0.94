import Direct300.Schedule

namespace Direct300.S4557

def slice : Slice := ⟨16128652533, 16132029288, 53048651776, 53060295725, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211048 := by decide +kernel

def plan : Schedule 16128652533 16132029288 53048651776 53060295725 :=
  .leaf slice bounds.1

end Direct300.S4557
