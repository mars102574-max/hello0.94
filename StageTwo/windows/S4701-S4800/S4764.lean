import Direct300.Schedule

namespace Direct300.S4764

def slice : Slice := ⟨16826956439, 16830326602, 55458949304, 55470593251, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210636 := by decide +kernel

def plan : Schedule 16826956439 16830326602 55458949304 55470593251 :=
  .leaf slice bounds.1

end Direct300.S4764
