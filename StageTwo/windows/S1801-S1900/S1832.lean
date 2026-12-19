import Direct300.Schedule

namespace Direct300.S1832

def slice : Slice := ⟨6765283543, 6768801654, 21316198247, 21327843255, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219882 := by decide +kernel

def plan : Schedule 6765283543 6768801654 21316198247 21327843255 :=
  .leaf slice bounds.1

end Direct300.S1832
