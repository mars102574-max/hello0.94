import Direct300.Schedule

namespace Direct300.S1833

def slice : Slice := ⟨6768801654, 6772319678, 21327843255, 21339488267, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219877 := by decide +kernel

def plan : Schedule 6768801654 6772319678 21327843255 21339488267 :=
  .leaf slice bounds.1

end Direct300.S1833
