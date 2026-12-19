import Direct300.Schedule

namespace Direct300.S1499

def slice : Slice := ⟨5588503595, 5592054321, 17438410109, 17450055117, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221921 := by decide +kernel

def plan : Schedule 5588503595 5592054321 17438410109 17450055117 :=
  .leaf slice bounds.1

end Direct300.S1499
