import Direct300.Schedule

namespace Direct300.S8850

def slice : Slice := ⟨30394627861, 30397908670, 103036126575, 103047770523, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205051 := by decide +kernel

def plan : Schedule 30394627861 30397908670 103036126575 103047770523 :=
  .leaf slice bounds.1

end Direct300.S8850
