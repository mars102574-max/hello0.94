import Direct300.Schedule

namespace Direct300.S8288

def slice : Slice := ⟨28548241134, 28551531189, 96492227009, 96503870959, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205629 := by decide +kernel

def plan : Schedule 28548241134 28551531189 96492227009 96503870959 :=
  .leaf slice bounds.1

end Direct300.S8288
