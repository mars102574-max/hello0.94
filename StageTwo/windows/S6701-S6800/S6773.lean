import Direct300.Schedule

namespace Direct300.S6773

def slice : Slice := ⟨23542794995, 23546113819, 78851643659, 78863287607, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207427 := by decide +kernel

def plan : Schedule 23542794995 23546113819 78851643659 78863287607 :=
  .leaf slice bounds.1

end Direct300.S6773
