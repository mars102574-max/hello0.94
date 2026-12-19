import Direct300.Schedule

namespace Direct300.S6625

def slice : Slice := ⟨23051373111, 23054695114, 77128339146, 77139983096, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207626 := by decide +kernel

def plan : Schedule 23051373111 23054695114 77128339146 77139983096 :=
  .leaf slice bounds.1

end Direct300.S6625
