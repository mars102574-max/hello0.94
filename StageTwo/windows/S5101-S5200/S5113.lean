import Direct300.Schedule

namespace Direct300.S5113

def slice : Slice := ⟨18001303601, 18004663324, 59522687647, 59534331594, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209983 := by decide +kernel

def plan : Schedule 18001303601 18004663324 59522687647 59534331594 :=
  .leaf slice bounds.1

end Direct300.S5113
