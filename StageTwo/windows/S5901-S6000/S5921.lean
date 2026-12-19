import Direct300.Schedule

namespace Direct300.S5921

def slice : Slice := ⟨20707069067, 20710407326, 68930998766, 68942642716, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208642 := by decide +kernel

def plan : Schedule 20707069067 20710407326 68930998766 68942642716 :=
  .leaf slice bounds.1

end Direct300.S5921
