import Direct300.Schedule

namespace Direct300.S6613

def slice : Slice := ⟨23011507378, 23014829642, 76988611755, 77000255703, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207642 := by decide +kernel

def plan : Schedule 23011507378 23014829642 76988611755 77000255703 :=
  .leaf slice bounds.1

end Direct300.S6613
