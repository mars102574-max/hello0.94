import Direct300.Schedule

namespace Direct300.S7885

def slice : Slice := ⟨27220935912, 27224233026, 91799715398, 91811359347, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206070 := by decide +kernel

def plan : Schedule 27220935912 27224233026 91799715398 91811359347 :=
  .leaf slice bounds.1

end Direct300.S7885
