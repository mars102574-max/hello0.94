import Direct300.Schedule

namespace Direct300.S7765

def slice : Slice := ⟨26825150889, 26828450180, 90402441472, 90414085420, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206206 := by decide +kernel

def plan : Schedule 26825150889 26828450180 90402441472 90414085420 :=
  .leaf slice bounds.1

end Direct300.S7765
