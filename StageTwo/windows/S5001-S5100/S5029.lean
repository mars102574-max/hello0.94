import Direct300.Schedule

namespace Direct300.S5029

def slice : Slice := ⟨17718983413, 17722345577, 58544595895, 58556239844, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210136 := by decide +kernel

def plan : Schedule 17718983413 17722345577 58544595895 58556239844 :=
  .leaf slice bounds.1

end Direct300.S5029
