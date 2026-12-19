import Direct300.Schedule

namespace Direct300.S6011

def slice : Slice := ⟨21007414541, 21010750608, 69978954212, 69990598161, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208505 := by decide +kernel

def plan : Schedule 21007414541 21010750608 69978954212 69990598161 :=
  .leaf slice bounds.1

end Direct300.S6011
