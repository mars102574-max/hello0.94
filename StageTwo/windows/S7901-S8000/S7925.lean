import Direct300.Schedule

namespace Direct300.S7925

def slice : Slice := ⟨27352806447, 27356102843, 92265473375, 92277117325, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206025 := by decide +kernel

def plan : Schedule 27352806447 27356102843 92265473375 92277117325 :=
  .leaf slice bounds.1

end Direct300.S7925
