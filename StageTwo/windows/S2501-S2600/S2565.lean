import Direct300.Schedule

namespace Direct300.S2565

def slice : Slice := ⟨9323315078, 9326779773, 29851990161, 29863635169, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216544 := by decide +kernel

def plan : Schedule 9323315078 9326779773 29851990161 29863635169 :=
  .leaf slice bounds.1

end Direct300.S2565
