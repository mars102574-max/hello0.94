import Direct300.Schedule

namespace Direct300.S6612

def slice : Slice := ⟨23008185092, 23011507378, 76976967805, 76988611755, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207643 := by decide +kernel

def plan : Schedule 23008185092 23011507378 76976967805 76988611755 :=
  .leaf slice bounds.1

end Direct300.S6612
