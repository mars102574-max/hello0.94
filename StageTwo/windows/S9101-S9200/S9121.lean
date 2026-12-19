import Direct300.Schedule

namespace Direct300.S9121

def slice : Slice := ⟨31283152541, 31286429117, 106191636863, 106203280813, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204786 := by decide +kernel

def plan : Schedule 31283152541 31286429117 106191636863 106203280813 :=
  .leaf slice bounds.1

end Direct300.S9121
