import Direct300.Schedule

namespace Direct300.S2110

def slice : Slice := ⟨7740105131, 7743600623, 24553510869, 24565155877, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218469 := by decide +kernel

def plan : Schedule 7740105131 7743600623 24553510869 24565155877 :=
  .leaf slice bounds.1

end Direct300.S2110
