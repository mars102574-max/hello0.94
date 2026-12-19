import Direct300.Schedule

namespace Direct300.S5123

def slice : Slice := ⟨18034899541, 18038258977, 59639127139, 59650771089, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209965 := by decide +kernel

def plan : Schedule 18034899541 18038258977 59639127139 59650771089 :=
  .leaf slice bounds.1

end Direct300.S5123
