import Direct300.Schedule

namespace Direct300.S5501

def slice : Slice := ⟨19302771659, 19306120648, 64040540016, 64052183965, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209312 := by decide +kernel

def plan : Schedule 19302771659 19306120648 64040540016 64052183965 :=
  .leaf slice bounds.1

end Direct300.S5501
