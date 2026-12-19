import Direct300.Schedule

namespace Direct300.S2880

def slice : Slice := ⟨10411805497, 10415252173, 33520168128, 33531813137, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215418 := by decide +kernel

def plan : Schedule 10411805497 10415252173 33520168128 33531813137 :=
  .leaf slice bounds.1

end Direct300.S2880
