import Direct300.Schedule

namespace Direct300.S1512

def slice : Slice := ⟨5634654527, 5638203837, 17589795231, 17601440239, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221832 := by decide +kernel

def plan : Schedule 5634654527 5638203837 17589795231 17601440239 :=
  .leaf slice bounds.1

end Direct300.S1512
