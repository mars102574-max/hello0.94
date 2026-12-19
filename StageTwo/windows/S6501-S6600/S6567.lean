import Direct300.Schedule

namespace Direct300.S6567

def slice : Slice := ⟨22858659623, 22861982893, 76452990081, 76464634032, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207705 := by decide +kernel

def plan : Schedule 22858659623 22861982893 76452990081 76464634032 :=
  .leaf slice bounds.1

end Direct300.S6567
