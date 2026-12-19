import Direct300.Schedule

namespace Direct300.S4073

def slice : Slice := ⟨14490225222, 14493619063, 47412664378, 47424309388, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212116 := by decide +kernel

def plan : Schedule 14490225222 14493619063 47412664378 47424309388 :=
  .leaf slice bounds.1

end Direct300.S4073
