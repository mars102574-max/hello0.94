import Direct300.Schedule

namespace Direct300.S5632

def slice : Slice := ⟨19741264690, 19744610240, 65565897387, 65577541339, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209097 := by decide +kernel

def plan : Schedule 19741264690 19744610240 65565897387 65577541339 :=
  .leaf slice bounds.1

end Direct300.S5632
