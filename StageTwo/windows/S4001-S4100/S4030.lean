import Direct300.Schedule

namespace Direct300.S4030

def slice : Slice := ⟨14344255045, 14347650480, 46911928973, 46923573980, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212215 := by decide +kernel

def plan : Schedule 14344255045 14347650480 46911928973 46923573980 :=
  .leaf slice bounds.1

end Direct300.S4030
