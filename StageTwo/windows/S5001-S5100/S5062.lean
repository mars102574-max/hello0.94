import Direct300.Schedule

namespace Direct300.S5062

def slice : Slice := ⟨17829919381, 17833280581, 58928846225, 58940490174, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210075 := by decide +kernel

def plan : Schedule 17829919381 17833280581 58928846225 58940490174 :=
  .leaf slice bounds.1

end Direct300.S5062
