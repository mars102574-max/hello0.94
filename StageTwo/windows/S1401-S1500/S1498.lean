import Direct300.Schedule

namespace Direct300.S1498

def slice : Slice := ⟨5584952759, 5588503595, 17426765100, 17438410109, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221928 := by decide +kernel

def plan : Schedule 5584952759 5588503595 17426765100 17438410109 :=
  .leaf slice bounds.1

end Direct300.S1498
