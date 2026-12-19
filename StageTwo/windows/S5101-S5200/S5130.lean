import Direct300.Schedule

namespace Direct300.S5130

def slice : Slice := ⟨18058414989, 18061774224, 59720634785, 59732278734, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209953 := by decide +kernel

def plan : Schedule 18058414989 18061774224 59720634785 59732278734 :=
  .leaf slice bounds.1

end Direct300.S5130
