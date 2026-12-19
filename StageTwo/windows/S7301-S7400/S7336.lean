import Direct300.Schedule

namespace Direct300.S7336

def slice : Slice := ⟨25408032433, 25411339818, 85407187176, 85418831123, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206712 := by decide +kernel

def plan : Schedule 25408032433 25411339818 85407187176 85418831123 :=
  .leaf slice bounds.1

end Direct300.S7336
