import Direct300.Schedule

namespace Direct300.S1190

def slice : Slice := ⟨4485660922, 4489245902, 13840154354, 13851786323, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224062 := by decide +kernel

def plan : Schedule 4485660922 4489245902 13840154354 13851786323 :=
  .leaf slice bounds.1

end Direct300.S1190
