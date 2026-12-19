import Direct300.Schedule

namespace Direct300.S4756

def slice : Slice := ⟨16799994013, 16803364425, 55365797709, 55377441658, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210651 := by decide +kernel

def plan : Schedule 16799994013 16803364425 55365797709 55377441658 :=
  .leaf slice bounds.1

end Direct300.S4756
