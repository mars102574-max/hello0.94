import Direct300.Schedule

namespace Direct300.S5114

def slice : Slice := ⟨18004663324, 18008023019, 59534331594, 59545975544, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209981 := by decide +kernel

def plan : Schedule 18004663324 18008023019 59534331594 59545975544 :=
  .leaf slice bounds.1

end Direct300.S5114
