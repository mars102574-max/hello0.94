import Direct300.Schedule

namespace Direct300.S8849

def slice : Slice := ⟨30391347036, 30394627861, 103024482627, 103036126575, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205052 := by decide +kernel

def plan : Schedule 30391347036 30394627861 103024482627 103036126575 :=
  .leaf slice bounds.1

end Direct300.S8849
