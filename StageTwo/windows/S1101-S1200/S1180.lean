import Direct300.Schedule

namespace Direct300.S1180

def slice : Slice := ⟨4449803370, 4453389761, 13723834658, 13735466626, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224150 := by decide +kernel

def plan : Schedule 4449803370 4453389761 13723834658 13735466626 :=
  .leaf slice bounds.1

end Direct300.S1180
