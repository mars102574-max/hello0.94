import Direct300.Schedule

namespace Direct300.S6772

def slice : Slice := ⟨23539476149, 23542794995, 78839999709, 78851643659, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207428 := by decide +kernel

def plan : Schedule 23539476149 23542794995 78839999709 78851643659 :=
  .leaf slice bounds.1

end Direct300.S6772
