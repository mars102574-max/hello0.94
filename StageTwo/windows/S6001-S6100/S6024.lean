import Direct300.Schedule

namespace Direct300.S6024

def slice : Slice := ⟨21050781527, 21054117280, 70130325555, 70141969503, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208485 := by decide +kernel

def plan : Schedule 21050781527 21054117280 70130325555 70141969503 :=
  .leaf slice bounds.1

end Direct300.S6024
