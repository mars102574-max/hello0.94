import Direct300.Schedule

namespace Direct300.S0162

def slice : Slice := ⟨673939511, 677897061, 1876074475, 1887722988, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 247347 := by decide +kernel

def plan : Schedule 673939511 677897061 1876074475 1887722988 :=
  .leaf slice bounds.1

end Direct300.S0162
