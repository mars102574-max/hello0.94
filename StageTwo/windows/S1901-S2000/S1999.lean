import Direct300.Schedule

namespace Direct300.S1999

def slice : Slice := ⟨7351627545, 7355131656, 23260914822, 23272559832, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219007 := by decide +kernel

def plan : Schedule 7351627545 7355131656 23260914822 23272559832 :=
  .leaf slice bounds.1

end Direct300.S1999
