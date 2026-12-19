import Direct300.Schedule

namespace Direct300.S8898

def slice : Slice := ⟨30552088831, 30555368880, 103595036148, 103606680097, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205004 := by decide +kernel

def plan : Schedule 30552088831 30555368880 103595036148 103606680097 :=
  .leaf slice bounds.1

end Direct300.S8898
