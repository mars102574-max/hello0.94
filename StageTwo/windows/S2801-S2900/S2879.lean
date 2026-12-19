import Direct300.Schedule

namespace Direct300.S2879

def slice : Slice := ⟨10408358767, 10411805497, 33508523120, 33520168128, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215421 := by decide +kernel

def plan : Schedule 10408358767 10411805497 33508523120 33520168128 :=
  .leaf slice bounds.1

end Direct300.S2879
