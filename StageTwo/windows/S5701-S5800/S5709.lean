import Direct300.Schedule

namespace Direct300.S5709

def slice : Slice := ⟨19998796509, 20002140077, 66462481492, 66474125442, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208973 := by decide +kernel

def plan : Schedule 19998796509 20002140077 66462481492 66474125442 :=
  .leaf slice bounds.1

end Direct300.S5709
