import Direct300.Schedule

namespace Direct300.S4930

def slice : Slice := ⟨17385983020, 17389348118, 57391844903, 57403488853, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210319 := by decide +kernel

def plan : Schedule 17385983020 17389348118 57391844903 57403488853 :=
  .leaf slice bounds.1

end Direct300.S4930
