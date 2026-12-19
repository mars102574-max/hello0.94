import Direct300.Schedule

namespace Direct300.S5524

def slice : Slice := ⟨19379791689, 19383140068, 64308350851, 64319994802, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209274 := by decide +kernel

def plan : Schedule 19379791689 19383140068 64308350851 64319994802 :=
  .leaf slice bounds.1

end Direct300.S5524
