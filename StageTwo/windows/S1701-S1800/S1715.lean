import Direct300.Schedule

namespace Direct300.S1715

def slice : Slice := ⟨6353042810, 6356571586, 19953732146, 19965377156, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220549 := by decide +kernel

def plan : Schedule 6353042810 6356571586 19953732146 19965377156 :=
  .leaf slice bounds.1

end Direct300.S1715
