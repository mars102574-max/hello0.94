import Direct300.Schedule

namespace Direct300.S2731

def slice : Slice := ⟨9897638560, 9901093477, 31785061725, 31796706733, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215933 := by decide +kernel

def plan : Schedule 9897638560 9901093477 31785061725 31796706733 :=
  .leaf slice bounds.1

end Direct300.S2731
