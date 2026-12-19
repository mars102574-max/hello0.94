import Direct300.Schedule

namespace Direct300.S5117

def slice : Slice := ⟨18014742322, 18018101930, 59569263443, 59580907392, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209976 := by decide +kernel

def plan : Schedule 18014742322 18018101930 59569263443 59580907392 :=
  .leaf slice bounds.1

end Direct300.S5117
