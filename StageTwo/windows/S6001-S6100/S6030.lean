import Direct300.Schedule

namespace Direct300.S6030

def slice : Slice := ⟨21070795685, 21074131294, 70200189251, 70211833202, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208476 := by decide +kernel

def plan : Schedule 21070795685 21074131294 70200189251 70211833202 :=
  .leaf slice bounds.1

end Direct300.S6030
