import Direct300.Schedule

namespace Direct300.S2003

def slice : Slice := ⟨7365643508, 7369147299, 23307494859, 23319139869, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218987 := by decide +kernel

def plan : Schedule 7365643508 7369147299 23307494859 23319139869 :=
  .leaf slice bounds.1

end Direct300.S2003
