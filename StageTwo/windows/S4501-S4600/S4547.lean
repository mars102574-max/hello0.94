import Direct300.Schedule

namespace Direct300.S4547

def slice : Slice := ⟨16094883182, 16098260264, 52932212284, 52943856231, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211068 := by decide +kernel

def plan : Schedule 16094883182 16098260264 52932212284 52943856231 :=
  .leaf slice bounds.1

end Direct300.S4547
