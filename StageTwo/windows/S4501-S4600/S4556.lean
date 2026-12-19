import Direct300.Schedule

namespace Direct300.S4556

def slice : Slice := ⟨16125275745, 16128652533, 53037007828, 53048651776, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211050 := by decide +kernel

def plan : Schedule 16125275745 16128652533 53037007828 53048651776 :=
  .leaf slice bounds.1

end Direct300.S4556
