import Direct300.Schedule

namespace Direct300.S5178

def slice : Slice := ⟨18219626012, 18222983877, 60279544356, 60291188305, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209867 := by decide +kernel

def plan : Schedule 18219626012 18222983877 60279544356 60291188305 :=
  .leaf slice bounds.1

end Direct300.S5178
